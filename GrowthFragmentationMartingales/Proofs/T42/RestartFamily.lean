/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SideFamily
public import GrowthFragmentationMartingales.Proofs.T42.TaggedPath
public import GrowthFragmentationMartingales.Proofs.L32.TemporalDecomposition

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Drivers obtained by adjoining daughter rows to a root driver. -/
@[expose] def assembleDrivers (d : KilledDriver) (D : ℕ → DrivingArray) : DrivingArray :=
  fun u => match u with
    | [] => d
    | k :: v => D ((k :: v).getLast (by simp)) (k :: v).dropLast

@[simp] theorem assembleDrivers_nil (d : KilledDriver) (D : ℕ → DrivingArray) :
    assembleDrivers d D [] = d := rfl

@[simp] theorem assembleDrivers_append (d : KilledDriver) (D : ℕ → DrivingArray)
    (u : Ulam) (j : ℕ) :
    assembleDrivers d D (u ++ [j]) = D j u := by
  have h (v : Ulam) (hv : v ≠ []) :
      assembleDrivers d D v = D (v.getLast hv) v.dropLast := by
    cases v with
    | nil => exact (hv rfl).elim
    | cons => rfl
  rw [h _ (by simp)]
  simp

/-- View the future of a mother past a living cut in the restarted coordinates.
Only the daughter rows indexed by later births contribute. -/
theorem lateRows_eq_restartAssembly {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {s : ℝ≥0} (d : KilledDriver) (hlive : 0 < motherPath α x d s)
    (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) (t : ℝ≥0) :
    let f := motherPath α x d
    let g := restartedMother α x s d
    rootAtom (f (s + t)) +
        Measure.sum (fun k : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k} =>
          daughterContribution α (negJumpTime f k) (negJumpSize f k) (D k) (s + t)) =
      assemblePopulation α (negJumpTime g) (negJumpSize g) (fun j => D (futureRank α x s d j)) (g t) t := by
  classical
  let f := motherPath α x d
  let g := restartedMother α x s d
  have hg : f (s + t) = g t := cellProcess_restart_clockCut d.1.2 hx hlive t
  change rootAtom (f (s + t)) + Measure.sum (fun k : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k} =>
    daughterContribution α (negJumpTime f k) (negJumpSize f k) (D k) (s + t)) = _
  rw [hg, assemblePopulation]
  congr 1
  obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks hx hq d hlive hfin
  let P (k : ℕ) := daughterContribution α (negJumpTime f k) (negJumpSize f k) (D k) (s + t)
  let R (j : ℕ) := daughterContribution α (negJumpTime g j) (negJumpSize g j)
    (D (futureRank α x s d j)) t
  ext A hA
  simp only [Measure.sum_apply _ hA]
  change (∑' (k : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k}), P k A) = ∑' j, R j A
  have hP : (∑' k : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k}, P k A) =
      ∑' k : {k : ℕ // ∃ v > s, IsRankedNegJump f k v}, P k A := by
    change (∑' k : ↑{k : ℕ | (s : ℝ≥0∞) < negJumpTime f k}, P k A) =
      ∑' k : ↑{k : ℕ | ∃ v > s, IsRankedNegJump f k v}, P k A
    rw [tsum_subtype {k : ℕ | (s : ℝ≥0∞) < negJumpTime f k} (fun k => P k A),
      tsum_subtype {k : ℕ | ∃ v > s, IsRankedNegJump f k v} (fun k => P k A)]
    apply tsum_congr
    intro k
    by_cases h : negJumpTime f k = ⊤
    · have hnot : ¬ ∃ v > s, IsRankedNegJump f k v := by
        rintro ⟨v, _, hv⟩
        exact ENNReal.coe_ne_top ((negJumpTime_of_rank hv).symm.trans h)
      have hzero : P k A = 0 := by
        simp [P, daughterContribution, h]
      simp [Set.indicator, hzero, hnot]
    · obtain ⟨v, hv⟩ := negJumpTime_ne_top_iff.mp h
      have hh : ((s : ℝ≥0∞) < negJumpTime f k) ↔ ∃ v > s, IsRankedNegJump f k v := by
        constructor
        · intro hs
          rw [negJumpTime_of_rank hv, ENNReal.coe_lt_coe] at hs
          exact ⟨v, hs, hv⟩
        · rintro ⟨u, hu, hj⟩
          rw [negJumpTime_of_rank hj, ENNReal.coe_lt_coe]
          exact hu
      simp [Set.indicator, hh]
  have hR : (∑' j : {j : ℕ // ∃ v, IsRankedNegJump g j v}, R j A) = ∑' j, R j A := by
    change (∑' j : ↑{j : ℕ | ∃ v, IsRankedNegJump g j v}, R j A) = _
    rw [tsum_subtype {j : ℕ | ∃ v, IsRankedNegJump g j v} (fun j => R j A)]
    apply tsum_congr
    intro j
    by_cases hj : ∃ v, IsRankedNegJump g j v
    · exact indicator_of_mem (s := {j : ℕ | ∃ v, IsRankedNegJump g j v}) hj (fun j => R j A)
    · have htop : negJumpTime g j = ⊤ := not_ne_iff.mp (mt negJumpTime_ne_top_iff.mp hj)
      simp [Set.indicator, hj, R, daughterContribution, htop]
  rw [hP, ← hR, ← e.tsum_eq (fun k => P k A)]
  apply tsum_congr
  intro j
  have hj : negJumpTime g j ≠ ⊤ := negJumpTime_ne_top_iff.mpr j.2
  obtain ⟨hsel, hsize⟩ := futureRank_selected_of_realized hx hq d hlive hfin hj
  have ht := (he j).1.trans (futureRank_spec hsel).symm
  have hefin : negJumpTime f (e j) ≠ ⊤ := by
    obtain ⟨v, _, hv⟩ := (e j).2
    exact negJumpTime_ne_top_iff.mpr ⟨v, hv⟩
  have hidx := rank_eq_of_time_eq hefin ht
  change daughterContribution α (negJumpTime f (e j)) (negJumpSize f (e j)) (D (e j)) (s + t) A =
    daughterContribution α (negJumpTime g j) (negJumpSize g j) (D (futureRank α x s d j)) t A
  rw [(he j).1, (he j).2, hidx]
  have ht' : (s : ℝ≥0∞) + negJumpTime g j ≤ ((s + t : ℝ≥0) : ℝ≥0∞) ↔
      negJumpTime g j ≤ (t : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]
  rw [daughterContribution, daughterContribution]
  by_cases h : negJumpTime g j ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left (ht'.mpr h), ite_eq_left h,
      ENNReal.toNNReal_add ENNReal.coe_ne_top hj, ENNReal.toNNReal_coe, add_tsub_add_eq_tsub_left]
  · rw [ite_eq_right (mt ht'.mp h), ite_eq_right h]

/-- The restarted mother with later-born daughter rows is an ordinary cell
assembly, with the mother's mass at the cut as its starting size. -/
theorem lateRows_eq_restartedPopulation {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {s : ℝ≥0} (d : KilledDriver) (hlive : 0 < motherPath α x d s)
    (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) (t : ℝ≥0) :
    let f := motherPath α x d
    let d' := assembleDrivers (motherRestartDriver α x s d) (fun j => D (futureRank α x s d j))
    rootAtom (f (s + t)) +
        Measure.sum (fun k : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k} =>
          daughterContribution α (negJumpTime f k) (negJumpSize f k) (D k) (s + t)) =
      enrichedPop α (f s) (fun v => (d' v).1.1) (fun v => (d' v).2) t := by
  dsimp only
  rw [lateRows_eq_restartAssembly hx hq d hlive hfin, enrichedPop_eq_assemblePopulation]
  simp only [assembleDrivers_nil, assembleDrivers_append]
  rfl

/-- A daughter's subtree contributes zero before its birth, including when
the daughter is absent. -/
theorem subtreePop_eq_zero_before_birth {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {v : Ulam} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < birthTime α x y ζ v) :
    subtreePop α x y ζ v t = 0 := by
  unfold subtreePop
  apply Measure.sum_eq_zero.mpr
  intro u
  obtain ⟨w, hw⟩ := u.2
  have hb : birthTime α x y ζ v ≤ birthTime α x y ζ u := by
    rw [← hw, birthTime_subtree]
    exact le_self_add
  have ha : cellAt α x y ζ u t = 0 := by rw [cellAt, ite_eq_right (not_le_of_gt (ht.trans_le hb))]
  simp [ha]

/-- At the switch, the P7 side family is the population driven by the
restarted mother and her later-born daughter rows. -/
theorem sideFamily_eq_pop_of_switch {α x q : ℝ} (y : Ulam → KilledDriver)
    {ℓ : ℕ → ℕ} {n j : ℕ} (hq : 0 ≤ q) :
    let ξ := fun v => (y v).1.1
    let ζ := fun v => (y v).2
    let u := leafAncestor ℓ n
    let z := initialSize α x ξ ζ u
    let f := motherPath α z (y u)
    let s := (negJumpTime f (ℓ n)).toNNReal
    let Y := assembleDrivers (motherRestartDriver α z s (y u))
      (fun k v => y (v ++ futureRank α z s (y u) k :: u))
    labelDaughter α x ξ ζ ℓ n j = some (ℓ n) →
    birthTime α x ξ ζ u ≠ ⊤ → negJumpTime f (ℓ n) ≠ ⊤ →
    0 < z → 0 < f s → jumpPowerSum f q ⊤ ≠ ⊤ →
    sideFamily α x ξ ζ ℓ n j =
      pop α (labelJumpSize α x ξ ζ ℓ n j) (fun v => (Y v).1.1) (fun v => (Y v).2) := by
  dsimp only
  intro hj hb hs hz hl hf
  let ξ := fun v => (y v).1.1
  let ζ := fun v => (y v).2
  let u := leafAncestor ℓ n
  let z := initialSize α x ξ ζ u
  let f := motherPath α z (y u)
  let s := (negJumpTime f (ℓ n)).toNNReal
  let b := birthTime α x ξ ζ u
  let D (k : ℕ) (v : Ulam) := y (v ++ k :: u)
  let Y := assembleDrivers (motherRestartDriver α z s (y u))
    (fun k => D (futureRank α z s (y u) k))
  change labelDaughter α x ξ ζ ℓ n j = some (ℓ n) at hj
  have hcell : cell α x ξ ζ u = f := by
    unfold f motherPath
    simpa only [List.nil_append, cell, ξ, ζ, z] using cell_subtree α x ξ ζ u []
  have hbirth (k : ℕ) : birthTime α x ξ ζ (k :: u) = b + negJumpTime f k := by
    change b + negJumpTime (cell α x ξ ζ u) k = _
    rw [hcell]
  have hswitch : (birthTime α x ξ ζ (leafAncestor ℓ (n + 1))).toNNReal = b.toNNReal + s := by
    rw [leafAncestor_succ, hbirth, ENNReal.toNNReal_add hb hs]
  have hlate (k : ℕ) :
      ((b.toNNReal + s : ℝ≥0) : ℝ≥0∞) < birthTime α x ξ ζ (k :: u) ↔
        (s : ℝ≥0∞) < negJumpTime f k := by
    rw [hbirth, ENNReal.coe_add, ENNReal.coe_toNNReal hb,
      ENNReal.add_lt_add_iff_left hb]
  have hmother (t : ℝ≥0) :
      cellAt α x ξ ζ (leafAncestor ℓ n) ((b.toNNReal + s) + t) = f (s + t) := by
    change cellAt α x ξ ζ u _ = _
    rw [add_assoc, ← List.nil_append u, cellAt_subtree α x ξ ζ u [] hb]
    simp only [cellAt, birthTime, zero_le, ite_true, ENNReal.toNNReal_zero, tsub_zero, cell,
      List.nil_append]
    unfold f motherPath z ξ ζ
    rfl
  have hsize : labelJumpSize α x ξ ζ ℓ n j = f s := by
    rw [labelJumpSize, hj]
    simp only [taggedJumpSize, ite_true, ← show u = leafAncestor ℓ n from rfl, hcell]
    rfl
  funext t
  change sideFamily α x ξ ζ ℓ n j t = pop α (labelJumpSize α x ξ ζ ℓ n j)
    (fun v => (Y v).1.1) (fun v => (Y v).2) t
  rw [hsize, pop, ← lateRows_eq_restartedPopulation hz hq (y u) hl hf D t]
  rw [sideFamily, hj]
  simp only [ite_true, hswitch, hmother]
  let a := (birthTime α x ξ ζ (leafAncestor ℓ (n + 1))).toNNReal
  change ((if 0 < f (s + t) then Measure.dirac (f (s + t)) else 0) +
      Measure.sum (fun k : {k : ℕ // (a : ℝ≥0∞) <
        birthTime α x ξ ζ (k :: u)} => subtreePop α x ξ ζ (k.1 :: u) (b.toNNReal + s + t))) =
    (rootAtom (f (s + t)) +
      Measure.sum (fun k : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k} =>
        daughterContribution α (negJumpTime f k) (negJumpSize f k) (D k) (s + t))).map Prod.fst
  have hlate' (k : ℕ) : (a : ℝ≥0∞) < birthTime α x ξ ζ (k :: u) ↔
      (s : ℝ≥0∞) < negJumpTime f k := by
    unfold a
    rw [hswitch, hlate]
  let e : {k : ℕ // (s : ℝ≥0∞) < negJumpTime f k} ≃
      {k : ℕ // (a : ℝ≥0∞) < birthTime α x ξ ζ (k :: u)} :=
    ⟨fun k => ⟨k, (hlate' k).mpr k.2⟩, fun k => ⟨k, (hlate' k).mp k.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.add_apply, Measure.add_apply,
    Measure.sum_apply _ hA, Measure.sum_apply _ (measurable_fst hA),
    ← e.tsum_eq (fun k => subtreePop α x ξ ζ (k.1 :: u) (b.toNNReal + s + t) A)]
  congr 1
  · by_cases hr : 0 < f (s + t)
    · rw [rootAtom, ite_eq_left hr, ite_eq_left hr, Measure.dirac_apply' _ hA,
        Measure.dirac_apply' _ (measurable_fst hA)]
      rfl
    · simp [rootAtom, hr]
  · apply tsum_congr
    intro k
    change subtreePop α x ξ ζ (k.1 :: u) (b.toNNReal + s + t) A =
      daughterContribution α (negJumpTime f k) (negJumpSize f k) (D k) (s + t)
        (Prod.fst ⁻¹' A)
    have hle : birthTime α x ξ ζ (k.1 :: u) ≤ ((b.toNNReal + s + t : ℝ≥0) : ℝ≥0∞) ↔
        negJumpTime f k ≤ ((s + t : ℝ≥0) : ℝ≥0∞) := by
      rw [hbirth, add_assoc, ENNReal.coe_add, ENNReal.coe_toNNReal hb,
        ENNReal.add_le_add_iff_left hb]
    by_cases hk : negJumpTime f k ≤ ((s + t : ℝ≥0) : ℝ≥0∞)
    · have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hk
      have hb' := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle.mpr hk)
      have ht : b.toNNReal + s + t = (birthTime α x ξ ζ (k.1 :: u)).toNNReal +
          (s + t - (negJumpTime f k).toNNReal) := by
        have hkt : (negJumpTime f k).toNNReal ≤ s + t := by
          simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hk
        rw [hbirth, ENNReal.toNNReal_add hb hfin]
        change b.toNNReal + s + t = (b.toNNReal + (negJumpTime f k).toNNReal) +
          (s + t - (negJumpTime f k).toNNReal)
        rw [add_assoc, add_assoc, add_tsub_cancel_of_le hkt]
      have hshift : Measurable (shiftGen 1) :=
        measurable_fst.prodMk ((measurable_of_countable (fun n : ℕ => n + 1)).comp measurable_snd)
      rw [ht, subtreePop_eq_pop hb', daughterContribution, ite_eq_left hk, pop,
        Measure.map_apply measurable_fst hA, Measure.map_apply hshift (measurable_fst hA)]
      simp only [initialSize, hcell]
      rfl
    · rw [subtreePop_eq_zero_before_birth (lt_of_not_ge (mt hle.mp hk)),
        daughterContribution, ite_eq_right hk]
      simp

end GrowthFragmentationMartingales.N21
