/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.TaggedJumpReadback
public import GrowthFragmentationMartingales.Proofs.T42.SpineLaw
public import BGW.ContinuumTrees.ExcursionCarrier

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N6 N21

theorem isCadlag_maxTime (f : DLoc) (a : ℝ≥0) :
    IsCadlag (fun t => f.1 (max a t)) := by
  constructor
  · intro t
    by_cases h : a ≤ t
    · refine (f.2.isRightContinuous t).congr ?_ ?_
      · exact fun u hu => by rw [max_eq_right (h.trans hu.le)]
      · rw [max_eq_right h]
    · have hlt : t < a := lt_of_not_ge h
      change Tendsto (fun u : ℝ≥0 => f.1 (max a u)) (𝓝[>] t) (𝓝 (f.1 (max a t)))
      rw [max_eq_left hlt.le]
      apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hlt)] with u hu
      exact congrArg f.1 (max_eq_left hu.le).symm
  · intro t
    by_cases h : a < t
    · obtain ⟨l, hl⟩ := f.2.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with u hu
      rw [max_eq_right hu.le]
    · refine ⟨f.1 a, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      exact congrArg f.1 (max_eq_left ((show u < t from hu).le.trans (le_of_not_gt h))).symm

/-- Retain the jumps in a half-open interval of absolute times by extending
the endpoint values constantly on the two sides. -/
noncomputable def intervalPath (f : DLoc) (a b : ℝ≥0) : DLoc :=
  BGW.StableTrees.stopLoc b ⟨fun t => f.1 (max a t), isCadlag_maxTime f a⟩

@[simp] theorem intervalPath_apply (f : DLoc) (a b t : ℝ≥0) :
    (intervalPath f a b).1 t = f.1 (max a (min t b)) := rfl

theorem measurable_intervalPath {A : Type*} [MeasurableSpace A]
    {f : A → DLoc} {a b : A → ℝ≥0} (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => intervalPath (f w) (a w) (b w)) := by
  apply measurable_dloc_of_eval
  intro t
  exact DLoc.measurable_eval₂.comp (hf.prodMk (ha.max (measurable_const.min hb)))

/-- The clamped path has exactly the negative jumps in `Ioc a b`. -/
theorem negJump_intervalPath (f : DLoc) (a b s : ℝ≥0) :
    negJump (intervalPath f a b).1 s = if s ∈ Ioc a b then negJump f.1 s else 0 := by
  let g : DLoc := ⟨fun t => f.1 (max a t), isCadlag_maxTime f a⟩
  have he : negJump (intervalPath f a b).1 s =
      if s ≤ b then negJump g.1 s else 0 :=
    negJump_stop (f := g.1) (t := b) (intervalPath f a b).2 s
  rw [he]
  by_cases hs : s ≤ b
  · rw [ite_eq_left hs]
    by_cases ha : a < s
    · have hL : Function.leftLim g.1 s = Function.leftLim f.1 s := by
        let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, ha⟩
        apply leftLim_eq_of_tendsto
        refine (f.2.tendsto_nhdsLT_leftLim s).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ha)] with t ht
        change f.1 t = f.1 (max a t)
        rw [max_eq_right ht.le]
      rw [ite_eq_left ⟨ha, hs⟩, negJump, negJump, hL]
      simp only [g, max_eq_right ha.le]
    · rw [ite_eq_right (show s ∉ Ioc a b from fun h => ha h.1)]
      by_cases h0 : s = 0
      · rw [h0, negJump_zero]
      have hL : Function.leftLim g.1 s = f.1 a := by
        let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h0⟩
        apply leftLim_eq_of_tendsto
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Iio s)] with t ht
        change f.1 a = f.1 (max a t)
        exact congrArg f.1 (max_eq_left ((show t < s from ht).le.trans (le_of_not_gt ha))).symm
      rw [negJump, hL]
      simp [g, max_eq_left (le_of_not_gt ha)]
  · rw [ite_eq_right hs, ite_eq_right (show s ∉ Ioc a b from fun h => hs h.2)]

/-- Rank times for the jumps of the tagged mass during one generation,
including its terminating switch. -/
noncomputable def taggedIntervalRank (f : DLoc) (p : ℝ≥0 → ℝ × ℕ) (n r : ℕ) : ℝ≥0∞ :=
  negJumpTime (intervalPath f (taggedBirthFromPath p n).toNNReal
    (taggedBirthFromPath p (n + 1)).toNNReal).1 r

theorem measurable_taggedIntervalRank (n r : ℕ) :
    Measurable (fun p : DLoc × (ℝ≥0 → ℝ × ℕ) => taggedIntervalRank p.1 p.2 n r) :=
  (measurable_rankedNegJump_dloc r).1.comp (measurable_intervalPath measurable_fst
    ((measurable_taggedBirthFromPath n).comp measurable_snd).ennreal_toNNReal
    ((measurable_taggedBirthFromPath (n + 1)).comp measurable_snd).ennreal_toNNReal)

/-- A negative jump within a generation interval has a daughter rank in
the mother, taking the selected daughter at the terminating switch. -/
theorem exists_labelDaughter_at_taggedJump {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n : ℕ} {s : ℝ≥0}
    (hy : ∀ u, IsCadlag (y u)) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hpow : jumpPowerSum (cell α x y ζ (leafAncestor ℓ n)) q ⊤ ≠ ⊤)
    (hs : s ∈ Ioc (birthTime α x y ζ (leafAncestor ℓ n)).toNNReal
      (birthTime α x y ζ (leafAncestor ℓ (n + 1))).toNNReal)
    (hj : 0 < negJump (fun t => (taggedPath α x y ζ ℓ t).1) s) :
    ∃ r j, labelDaughter α x y ζ ℓ n r = some j ∧ labelBirthTime α x y ζ ℓ n r = s := by
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ u
  let c := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  let f := cell α x y ζ u
  have hb : (b.toNNReal : ℝ≥0∞) = b := ENNReal.coe_toNNReal (hfin n)
  have hc : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal (hfin (n + 1))
  have hs₀ : b.toNNReal < s := hs.1
  have hs₁ : s ≤ c.toNNReal := hs.2
  have hcut : c = b + negJumpTime f (ℓ n) := by
    change birthTime α x y ζ (leafAncestor ℓ (n + 1)) = _
    rw [leafAncestor_succ, birthTime]
  have hτ : negJumpTime f (ℓ n) ≠ ⊤ := by
    have hh : c ≠ ⊤ := hfin (n + 1)
    rw [hcut, ENNReal.add_ne_top] at hh
    exact hh.2
  rcases hs₁.eq_or_lt with he | he
  · have hm : ℓ n ∈ labelSet α x y ζ ℓ n := by
      change negJumpTime f (ℓ n) ≤ negJumpTime f (ℓ n)
      exact le_rfl
    obtain ⟨r, hr, _⟩ := existsUnique_labelDaughter_of_mem hy hτ hm
    refine ⟨r, ℓ n, hr, ?_⟩
    rw [labelBirthTime, hr]
    change b + negJumpTime f (ℓ n) = _
    rw [← hcut, he, hc]
  · let d := s - b.toNNReal
    have hd : 0 < d := tsub_pos_of_lt hs₀
    have hbd : b.toNNReal + d = s := add_tsub_cancel_of_le hs₀.le
    have hbs : b ≤ (s : ℝ≥0∞) := hb ▸ ENNReal.coe_le_coe.mpr hs₀.le
    have hsc : (s : ℝ≥0∞) < c := hc ▸ ENNReal.coe_lt_coe.mpr he
    have hmass : (taggedPath α x y ζ ℓ s).1 = f d := by
      rw [taggedPath_eq_of_birthInterval hbs hsc]
      change cellAt α x y ζ u s = _
      rw [cellAt, ite_eq_left hbs]
    have hfpos : 0 < f d := by
      unfold negJump at hj
      split_ifs at hj with h
      · exact hmass ▸ h.1
      · exact (lt_irrefl _ hj).elim
    have hfc : IsCadlag (fun t => f (min t d)) := by
      have hh := hfpos
      change 0 < cell α x y ζ u d at hh
      rw [cell_eq_cellProcess] at hh
      have hz : 0 < initialSize α x y ζ u := by
        by_contra hn
        simp [cellProcess, hn] at hh
      simpa only [f, cell_eq_cellProcess] using N5.isCadlag_cellProcess_stop (hy u) hz hh
    have hle : ((b.toNNReal + d : ℝ≥0) : ℝ≥0∞) ≤ c := by rw [hbd]; exact hsc.le
    have hleft := leftLim_taggedPath_eq_mother (α := α) (x := x) (y := y) (ζ := ζ)
      (ℓ := ℓ) (n := n) (d := d) (hfin n) hd hle hfc
    change Function.leftLim (fun t => (taggedPath α x y ζ ℓ t).1) (b.toNNReal + d) =
      Function.leftLim f d at hleft
    rw [hbd] at hleft
    have hfj : 0 < negJump f d := by
      unfold negJump at hj ⊢
      simpa only [hmass, hleft] using hj
    obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq hpow hfj
    have htime : b + (d : ℝ≥0∞) = s := by rw [← hb, ← ENNReal.coe_add, hbd]
    have hm : j ∈ labelSet α x y ζ ℓ n := by
      change negJumpTime f j ≤ negJumpTime f (ℓ n)
      rw [negJumpTime_of_rank hj, ← ENNReal.add_le_add_iff_left (hfin n), ← hcut, htime]
      exact hsc.le
    obtain ⟨r, hr, _⟩ := existsUnique_labelDaughter_of_mem hy hτ hm
    refine ⟨r, j, hr, ?_⟩
    rw [labelBirthTime, hr]
    change b + negJumpTime f j = _
    rw [negJumpTime_of_rank hj, htime]

/-- The measured rank in the clamped tagged path gives exactly the
physical birth time and size of each side-family label, for any càdlàg path with
the negative jumps of the tagged mass during the generation. -/
theorem taggedIntervalRank_readback_of_negJump {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hpow : jumpPowerSum (cell α x y ζ (leafAncestor ℓ n)) q ⊤ ≠ ⊤)
    (f : DLoc) (hf : ∀ s ∈ Ioc (birthTime α x y ζ (leafAncestor ℓ n)).toNNReal
      (birthTime α x y ζ (leafAncestor ℓ (n + 1))).toNNReal,
      negJump f.1 s = negJump (fun t => (taggedPath α x y ζ ℓ t).1) s) :
    taggedIntervalRank f (taggedPath α x y ζ ℓ) n r = labelBirthTime α x y ζ ℓ n r ∧
      (if taggedIntervalRank f (taggedPath α x y ζ ℓ) n r = ⊤ then 0 else
        negJump f.1 (taggedIntervalRank f (taggedPath α x y ζ ℓ) n r).toNNReal) =
          labelJumpSize α x y ζ ℓ n r := by
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ u
  let t := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  let C := labelSet α x y ζ ℓ n
  let mother := cell α x y ζ u
  let g := intervalPath f b.toNNReal t.toNNReal
  let T (j : ℕ) := (b + negJumpTime mother j).toNNReal
  let Z (j : ℕ) := taggedJumpSize α x y ζ ℓ n j
  have ht : t = b + negJumpTime mother (ℓ n) := by
    change birthTime α x y ζ (leafAncestor ℓ (n + 1)) = _
    rw [leafAncestor_succ, birthTime]
  have hτ : negJumpTime mother (ℓ n) ≠ ⊤ := by
    have hh : t ≠ ⊤ := hfin (n + 1)
    rw [ht, ENNReal.add_ne_top] at hh
    exact hh.2
  have hfinJ {j : ℕ} (hj : j ∈ C) : negJumpTime mother j ≠ ⊤ := ne_top_of_le_ne_top hτ hj
  have hT {j : ℕ} (hj : j ∈ C) : (T j : ℝ≥0∞) = b + negJumpTime mother j :=
    ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hfin n, hfinJ hj⟩)
  have hTb {j : ℕ} (hj : j ∈ C) : T j ∈ Ioc b.toNNReal t.toNNReal := by
    have hpos : 0 < negJumpTime mother j := by
      obtain ⟨v, hv⟩ := negJumpTime_ne_top_iff.mp (hfinJ hj)
      rw [negJumpTime_of_rank hv]
      have hv₀ : 0 < v := by
        apply pos_of_ne_zero
        rintro rfl
        exact (lt_irrefl _) (by simpa only [negJump_zero] using hv.1)
      exact ENNReal.coe_pos.mpr hv₀
    refine ⟨ENNReal.coe_lt_coe.mp ?_, ENNReal.coe_le_coe.mp ?_⟩
    · rw [ENNReal.coe_toNNReal (hfin n), hT hj]
      exact ENNReal.lt_add_right (hfin n) hpos.ne'
    · rw [hT hj, ENNReal.coe_toNNReal (hfin (n + 1))]
      change b + negJumpTime mother j ≤ t
      rw [ht]
      exact add_le_add le_rfl (show negJumpTime mother j ≤ negJumpTime mother (ℓ n) from hj)
  have hZ {j : ℕ} (hj : j ∈ C) : negJump g.1 (T j) = Z j := by
    obtain ⟨l, hl, _⟩ := existsUnique_labelDaughter_of_mem hy hτ hj
    have he := labelJumpSize_eq_negJump_taggedPath hy hy₀ hfin hl
    rw [labelBirthTime, hl, labelJumpSize, hl] at he
    rw [negJump_intervalPath, ite_eq_left (hTb hj), hf _ (hTb hj)]
    exact he
  have hinj : InjOn T C := by
    intro i hi j hj hij
    apply rank_eq_of_time_eq (hfinJ hi)
    have he := congrArg (fun s : ℝ≥0 => (s : ℝ≥0∞)) hij
    rwa [hT hi, hT hj, ENNReal.add_right_inj (hfin n)] at he
  have htime_lt {i j : ℕ} (hi : i ∈ C) (hj : j ∈ C) :
      T i < T j ↔ negJumpTime mother i < negJumpTime mother j := by
    rw [← ENNReal.coe_lt_coe, hT hi, hT hj, ENNReal.add_lt_add_iff_left (hfin n)]
  have himage : T '' C = {s | 0 < negJump g.1 s} := by
    ext s
    constructor
    · rintro ⟨j, hj, rfl⟩
      change 0 < negJump g.1 (T j)
      rw [hZ hj]
      exact taggedJumpSize_pos_of_mem hτ hj
    · intro hs
      change 0 < negJump g.1 s at hs
      have hh := hs
      rw [negJump_intervalPath] at hh
      split_ifs at hh with hp
      · rw [hf s hp] at hh
        obtain ⟨l, j, hl, htj⟩ := exists_labelDaughter_at_taggedJump hy hq hfin hpow hp hh
        have hj := (labelDaughter_some_spec hl).1
        refine ⟨j, hj, ENNReal.coe_inj.mp ?_⟩
        rw [hT hj, ← htj, labelBirthTime, hl]
        rfl
      · exact (lt_irrefl _ hh).elim
  have hrank {j : ℕ} (hj : j ∈ C) :
      IsRankedNegJump g.1 r (T j) ↔ labelRank α x y ζ ℓ n j = r := by
    have hpos : 0 < negJump g.1 (T j) := by rw [hZ hj]; exact taggedJumpSize_pos_of_mem hτ hj
    let A := {i ∈ C | Z j < Z i ∨ (Z i = Z j ∧ negJumpTime mother j < negJumpTime mother i)}
    let E := {s | negJump g.1 (T j) < negJump g.1 s ∨
      (negJump g.1 s = negJump g.1 (T j) ∧ T j < s)}
    have he : T '' A = E := by
      ext s
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hI : i ∈ C := hi.1
        change negJump g.1 (T j) < negJump g.1 (T i) ∨ _ ∧ _
        rw [hZ hj, hZ hI, htime_lt hj hI]
        exact hi.2
      · intro hs
        have hP : 0 < negJump g.1 s :=
          hs.elim hpos.trans (fun h => h.1.symm ▸ hpos)
        have hmem : s ∈ T '' C := himage.symm ▸ (show s ∈ {s | 0 < negJump g.1 s} from hP)
        obtain ⟨i, hi, rfl⟩ := hmem
        refine ⟨i, ⟨hi, ?_⟩, rfl⟩
        change negJump g.1 (T j) < negJump g.1 (T i) ∨ _ ∧ _ at hs
        rwa [hZ hj, hZ hi, htime_lt hj hi] at hs
    have hcard : E.encard = A.encard := by
      rw [← he, (hinj.mono (fun _ hu => hu.1)).encard_image]
    change (0 < negJump g.1 (T j) ∧ E.encard = r) ↔ A.encard = r
    rw [and_iff_right hpos, hcard]
  have hread : taggedIntervalRank f (taggedPath α x y ζ ℓ) n r = negJumpTime g.1 r := by
    unfold taggedIntervalRank
    rw [taggedBirthFromPath_eq hfin, taggedBirthFromPath_eq hfin]
  rw [hread]
  cases hJ : labelDaughter α x y ζ ℓ n r with
  | none =>
    have hh : negJumpTime g.1 r = ⊤ := by
      by_contra hne
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hne
      have hmem : s ∈ T '' C := himage.symm ▸ (show s ∈ {s | 0 < negJump g.1 s} from hs.1)
      obtain ⟨j, hj, rfl⟩ := hmem
      obtain ⟨l, hl, _⟩ := existsUnique_labelDaughter_of_mem hy hτ hj
      have hR := (hrank hj).mp hs
      have hl' : l = r := Nat.cast_inj.mp (((labelDaughter_some_spec hl).2).symm.trans hR)
      rw [hl', hJ] at hl
      cases hl
    simp [labelBirthTime, labelJumpSize, hJ, hh]
  | some j =>
    have hj := (labelDaughter_some_spec hJ).1
    have hR := (hrank hj).mpr (labelDaughter_some_spec hJ).2
    have hh := negJumpTime_of_rank hR
    rw [hh, labelBirthTime, hJ, labelJumpSize, hJ]
    refine ⟨hT hj, ?_⟩
    simp only [ENNReal.coe_ne_top, ite_false, ENNReal.toNNReal_coe]
    have he := hZ hj
    rwa [negJump_intervalPath, ite_eq_left (hTb hj)] at he

/-- The rank readback for a càdlàg version of the entire tagged mass. -/
theorem taggedIntervalRank_readback {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hpow : jumpPowerSum (cell α x y ζ (leafAncestor ℓ n)) q ⊤ ≠ ⊤)
    (f : DLoc) (hf : f.1 = fun t => (taggedPath α x y ζ ℓ t).1) :
    taggedIntervalRank f (taggedPath α x y ζ ℓ) n r = labelBirthTime α x y ζ ℓ n r ∧
      (if taggedIntervalRank f (taggedPath α x y ζ ℓ) n r = ⊤ then 0 else
        negJump f.1 (taggedIntervalRank f (taggedPath α x y ζ ℓ) n r).toNNReal) =
          labelJumpSize α x y ζ ℓ n r :=
  taggedIntervalRank_readback_of_negJump hy hy₀ hq hfin hpow f fun _ _ => by rw [hf]

end GrowthFragmentationMartingales.N28
