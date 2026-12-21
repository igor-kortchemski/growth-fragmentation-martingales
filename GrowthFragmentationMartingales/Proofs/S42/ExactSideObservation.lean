/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SideAgeEvaluation
public import GrowthFragmentationMartingales.Proofs.S42.TiltedSideSuprema
public import GrowthFragmentationMartingales.Proofs.S42.EntranceEveLaw

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N21 N22 N26 N17
open BGW.Skorokhod (DLoc)

theorem tsum_sum_cases {I J : Type*} (F : I ⊕ J → ℝ≥0∞) :
    (∑' u, F u) = (∑' i, F (Sum.inl i)) + ∑' j, F (Sum.inr j) := by
  classical
  rw [show (∑' i, F (Sum.inl i)) = ∑' i : range (Sum.inl : I → I ⊕ J), F i from
    (Equiv.ofInjective Sum.inl Sum.inl_injective).tsum_eq (fun i : range (Sum.inl : I → I ⊕ J) => F i),
    show (∑' j, F (Sum.inr j)) = ∑' j : range (Sum.inr : J → I ⊕ J), F j from
    (Equiv.ofInjective Sum.inr Sum.inr_injective).tsum_eq (fun j : range (Sum.inr : J → I ⊕ J) => F j),
    tsum_subtype _ F, tsum_subtype _ F, ← ENNReal.tsum_add]
  apply tsum_congr
  intro u
  cases u <;> simp

private theorem pointPopulation_subtree (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (u : Ulam) (t : ℝ≥0) :
    pointPopulation (fun v => cellAt α x y l (v ++ u) t) = subtreePop α x y l u t := by
  let e (v : Ulam) : {w : Ulam // u <:+ w} := ⟨v ++ u, List.suffix_append v u⟩
  have he : Function.Bijective e :=
    ⟨fun _ _ h => List.append_cancel_right (congrArg Subtype.val h),
     fun w => by obtain ⟨v, hv⟩ := w.2; exact ⟨v, Subtype.ext hv⟩⟩
  ext S hS
  simp only [pointPopulation, subtreePop, Measure.sum_apply _ hS]
  exact (Equiv.ofBijective e he).tsum_eq (fun v => liveAtom (cellAt α x y l v.1 t) S)

private theorem cellWeight_le_supPower {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hx : 0 ≤ x) (hq : 0 < q) (u : Ulam) (t : ℝ≥0) :
    ENNReal.ofReal (cellAt α x y l u t ^ q) ≤ cellSupPower q (cell α x y l u) := by
  unfold cellAt
  split_ifs
  · have hh := birthWeight_le_cellSupPower hq (isRightContinuous_cell_all (α := α) (x := x) (l := l) hy u)
      (t - (birthTime α x y l u).toNNReal)
    unfold birthWeight at hh
    split_ifs at hh with hp
    · exact hh
    · have hzero : cell α x y l u (t - (birthTime α x y l u).toNNReal) = 0 := by
        apply le_antisymm (not_lt.mp hp)
        rw [cell_eq_cellProcess' α x y l u]
        exact cellProcess_nonneg (initialSize_nonneg hx y l u) _ _ _
      simp [hzero, Real.zero_rpow hq.ne']
  · simp [Real.zero_rpow hq.ne']

private theorem rightContinuous_shift_cellAt {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) (a : ℝ≥0) :
    IsRightContinuous (fun t => cellAt α x y l u (a + t)) := by
  intro t
  change Tendsto (fun s => cellAt α x y l u (a + s)) (𝓝[>] t) (𝓝 _)
  have he : Tendsto (fun s : ℝ≥0 => a + s) (𝓝[>] t) (𝓝[>] (a + t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin fun _ hs => add_lt_add_right hs a⟩
  exact (tendsto_cellAt_nhdsGT hy u (a + t)).comp he

/-- Exact evaluation on an ordinary population with summable lifetime suprema. -/
theorem sideAgeObservation_eq_pop {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hx : 0 ≤ x) (hq : 0 < q)
    (hb : (∑' u, cellSupPower q (cell α x y l u)) ≠ ⊤) (a : ℝ≥0) :
    sideAgeObservation (pop α x y l, a) = pop α x y l a := by
  have he := funext (pop_eq_pointPopulation α x y l)
  rw [he]
  exact sideAgeObservation_eq_of_pointPath (fun t u => cellAt_nonneg hx y l u t)
    (fun u t => tendsto_cellAt_nhdsGT hy u t) hq hb (fun t u => cellWeight_le_supPower hy hx hq u t) a

private theorem suffix_different_daughter {u v : Ulam} {i j : ℕ} (hij : i ≠ j) :
    ¬ j :: u <:+ v ++ i :: u := by
  rintro ⟨w, hw⟩
  have he : (w ++ [j]) ++ u = (v ++ [i]) ++ u := by
    simpa only [List.append_assoc, List.singleton_append] using hw
  have hh := List.append_cancel_right he
  have hi := congrArg List.getLast? hh
  have he' : i = j := by simpa using hi.symm
  exact hij he'

private theorem cellSupPower_subtree_le_offBranch {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (ℓ : ℕ → ℕ) (n k : ℕ) (hk : k ≠ ℓ n) :
    (∑' v : Ulam, cellSupPower q (cell α x y l (v ++ k :: leafAncestor ℓ n))) ≤
      offBranchSupPower q (n + 1) (cell α x y l, ℓ) := by
  classical
  unfold offBranchSupPower
  let F (u : Ulam) := if leafAncestor ℓ (n + 1) <:+ u then 0 else cellSupPower q (cell α x y l u)
  have he (v : Ulam) : F (v ++ k :: leafAncestor ℓ n) =
      cellSupPower q (cell α x y l (v ++ k :: leafAncestor ℓ n)) := by
    unfold F
    rw [N21.leafAncestor_succ, ite_eq_right (suffix_different_daughter hk)]
  simp_rw [← he]
  exact ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => List.append_cancel_right h) F

/-- Exact evaluation of each side family from a summable complement of the
selected daughter subtree. -/
theorem sideAgeObservation_eq_sideFamily {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hx : 0 ≤ x) (hq : 0 < q)
    (ℓ : ℕ → ℕ) (n j : ℕ)
    (hfin : birthTime α x y l (leafAncestor ℓ (n + 1)) ≠ ⊤)
    (hb : offBranchSupPower q (n + 1) (cell α x y l, ℓ) ≠ ⊤) (a : ℝ≥0) :
    sideAgeObservation (sideFamily α x y l ℓ n j, a) = sideFamily α x y l ℓ n j a := by
  classical
  let u := leafAncestor ℓ n
  let s := (birthTime α x y l (leafAncestor ℓ (n + 1))).toNNReal
  cases hJ : labelDaughter α x y l ℓ n j with
  | none =>
    rw [show sideFamily α x y l ℓ n j = fun _ => 0 from funext fun _ => by simp [sideFamily, hJ]]
    have H := sideAgeObservation_eq_of_pointPath (I := Unit) (z := fun _ _ => 0)
      (fun _ _ => le_rfl) (fun _ => IsRightContinuous.const) hq (B := fun _ => 0)
      (by simp) (fun _ _ => by simp [Real.zero_rpow hq.ne']) a
    simpa [pointPopulation, liveAtom] using H
  | some k =>
    by_cases hk : k = ℓ n
    · subst k
      let J := {k' : ℕ // (s : ℝ≥0∞) < birthTime α x y l (k' :: u)}
      let I := Unit ⊕ (J × Ulam)
      let addr : I → Ulam := Sum.elim (fun _ => u) (fun p => p.2 ++ p.1.1 :: u)
      have hi : Function.Injective addr := by
        intro i j h
        cases i with
        | inl i =>
          cases j with
          | inl j => cases i; cases j; rfl
          | inr j =>
            change u = j.2 ++ j.1.1 :: u at h
            have hh := congrArg List.length h
            simp only [List.length_append, List.length_cons] at hh
            omega
        | inr i =>
          cases j with
          | inl j =>
            change i.2 ++ i.1.1 :: u = u at h
            have hh := congrArg List.length h
            simp only [List.length_append, List.length_cons] at hh
            omega
          | inr j =>
            change i.2 ++ i.1.1 :: u = j.2 ++ j.1.1 :: u at h
            have hh : (i.2 ++ [i.1.1]) ++ u = (j.2 ++ [j.1.1]) ++ u := by
              simpa only [List.append_assoc, List.singleton_append] using h
            have hh' := List.append_cancel_right hh
            have he := congrArg List.getLast? hh'
            have he' : i.1.1 = j.1.1 := by simpa using he
            apply congrArg Sum.inr
            exact Prod.ext (Subtype.ext he') (List.append_cancel_right (he' ▸ hh'))
      have hj' (k : J) : k.1 ≠ ℓ n := by
        intro h
        have hh := k.2
        rw [h, show ℓ n :: u = leafAncestor ℓ (n + 1) from (N21.leafAncestor_succ ℓ n).symm] at hh
        change ((birthTime α x y l (leafAncestor ℓ (n + 1))).toNNReal : ℝ≥0∞) <
          birthTime α x y l (leafAncestor ℓ (n + 1)) at hh
        rw [ENNReal.coe_toNNReal hfin] at hh
        exact (lt_irrefl _ hh).elim
      have hnj (i : I) : ¬ leafAncestor ℓ (n + 1) <:+ addr i := by
        rw [N21.leafAncestor_succ]
        cases i with
        | inl k =>
          intro he
          have hlen := he.length_le
          simp [addr, u] at hlen
        | inr v => exact suffix_different_daughter (hj' v.1)
      let B (i : I) := cellSupPower q (cell α x y l (addr i))
      have hB : (∑' i, B i) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hb ?_
        unfold offBranchSupPower
        have H (i : I) : (if leafAncestor ℓ (n + 1) <:+ addr i then 0 else
            cellSupPower q (cell α x y l (addr i))) = B i := ite_eq_right (hnj i)
        change _ ≤ ∑' w : Ulam, if leafAncestor ℓ (n + 1) <:+ w then 0 else cellSupPower q (cell α x y l w)
        rw [show (∑' i, B i) = _ from tsum_congr fun i => (H i).symm]
        exact ENNReal.tsum_comp_le_tsum_of_injective hi (fun w : Ulam =>
          if leafAncestor ℓ (n + 1) <:+ w then 0 else cellSupPower q (cell α x y l w))
      let Z (t : ℝ≥0) (i : I) := cellAt α x y l (addr i) (s + t)
      have he (t : ℝ≥0) : sideFamily α x y l ℓ n j t = pointPopulation (Z t) := by
        simp only [sideFamily, hJ]
        ext S hS
        change (liveAtom (cellAt α x y l u (s + t)) +
          Measure.sum (fun k : J => subtreePop α x y l (k.1 :: u) (s + t))) S =
            (Measure.sum (fun i : Unit ⊕ (J × Ulam) => liveAtom (Z t i))) S
        rw [Measure.add_apply, Measure.sum_apply _ hS, Measure.sum_apply _ hS, tsum_sum_cases]
        rw [tsum_eq_single () (fun i hi => (hi (Subsingleton.elim _ _)).elim), ENNReal.tsum_prod']
        change liveAtom (cellAt α x y l u (s + t)) S + _ =
          liveAtom (cellAt α x y l u (s + t)) S + _
        congr 1
        apply tsum_congr
        intro k
        have H := congrArg (fun M : Measure ℝ => M S)
          (pointPopulation_subtree α x y l (k.1 :: u) (s + t)).symm
        simp only [pointPopulation, Measure.sum_apply _ hS] at H
        rw [H]
        apply tsum_congr
        intro w
        rfl
      rw [funext he]
      exact sideAgeObservation_eq_of_pointPath (fun t i => cellAt_nonneg hx _ _ _ _)
        (fun i => rightContinuous_shift_cellAt hy (addr i) s)
        hq hB (fun t i => cellWeight_le_supPower hy hx hq _ _) a
    · let v := k :: u
      let b := (birthTime α x y l v).toNNReal
      let Z (t : ℝ≥0) (w : Ulam) := cellAt α x y l (w ++ v) (b + t)
      have he (t : ℝ≥0) : sideFamily α x y l ℓ n j t = pointPopulation (Z t) := by
        simp only [sideFamily, hJ, ite_eq_right hk]
        exact (pointPopulation_subtree α x y l v (b + t)).symm
      have hB := ne_top_of_le_ne_top hb (cellSupPower_subtree_le_offBranch ℓ n k hk)
      rw [funext he]
      exact sideAgeObservation_eq_of_pointPath (fun t i => cellAt_nonneg hx _ _ _ _)
        (fun i => rightContinuous_shift_cellAt hy (i ++ v) b)
        hq hB (fun t i => cellWeight_le_supPower hy hx hq _ _) a

/-- A unit-start summable bound gives exact evaluation at every nonnegative
starting mass, on the same drivers. -/
theorem sideAgeObservation_eq_pop_of_unit {α q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hq : 0 < q)
    (hb : (∑' u, cellSupPower q (cell α 1 y l u)) ≠ ⊤)
    {z : ℝ} (hz : 0 ≤ z) (a : ℝ≥0) :
    sideAgeObservation (pop α z y l, a) = pop α z y l a := by
  apply sideAgeObservation_eq_pop hy hz hq
  rcases hz.eq_or_lt with he | hp
  · have hzero : (∑' u, cellSupPower q (cell α z y l u)) = 0 := by
      simp only [N21.cell_eq_zero_of_nonpos he.ge y l, cellSupPower, Pi.zero_apply,
        birthWeight, lt_irrefl, ite_false, iSup_const, tsum_zero]
    rw [hzero]
    exact ENNReal.zero_ne_top
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := z ^ q)) hb) ?_
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro u
    unfold cellSupPower
    apply iSup_le
    intro t
    have H := congrFun (cell_scale α hp 1 y l u) (t : ℝ≥0)
    rw [mul_one] at H
    rw [H, birthWeight_mul_mass hp]
    exact mul_le_mul_right (birthWeight_le_cellSupPower hq (isRightContinuous_cell_all (α := α) (x := 1) (l := l) hy u) _) _

/-- At fixed positive start the tilted population law equals that of the
ordinary entrance families after the passage cut, evaluated at their exact ages. -/
theorem map_tilted_population_eq_entranceCut {Ω A B : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure A} {ρ : Measure B} {c c' : Characteristics} {ω α x : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : A → Path} {N : A → ℝ≥0 → ℕ} {Z : B → Path}
    (hc : c.IsAdmissible ω) (hn : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    (hα : α < 0) (hx : 0 < x)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hη : IsMarkedDriver c ω η N ν) (hZ : IsEntranceLaw c' α Z ρ)
    {f : B → DLoc} (hf : Measurable f) (hfe : ∀ᵐ b ∂ρ, (f b).1 = Z b) :
    P.map (fun p => pop α x (ξ p.1) (ζ p.1)) =
      (ρ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun p t => cutEveSidePopulation (f p.1).1
          (fun j z d => pop α z (ξ (p.2 j)) (ζ (p.2 j)) d)
          (upperPassage x (f p.1).1).toNNReal t) := by
  classical
  let _ := hZ.1
  let _ := (h.isDriver []).isProbabilityMeasure
  let hroot : c.IsRoot ω := ⟨hc.2.1.le, hc.2.2.2.1⟩
  obtain ⟨p, hp, hk⟩ := exists_subcritical_power hc.2 hc.2.1
  have hp₀ : 0 < p := (le_max_left 0 0).trans_lt hp.1
  obtain ⟨r, hr, hkr⟩ := exists_subcritical_power hc.2 hp.2
  have hpr : p < r := (le_max_right 0 p).trans_lt hr.1
  have hgood : ∀ᵐ w ∂P, ∀ n : ℕ, offBranchSupPower p n
      (observe α x ξ ζ w) ≠ ⊤ :=
    ae_all_iff.mpr (ae_tilted_offBranchSupPower_ne_top hx hp₀ hpr hk hkr hroot hc.1 h hP)
  have hObs := map_tilted_sideObservation_eq_entranceCut hc hn hs hα hx h hP hη hZ hf hfe
    measurable_sideAgeObservation
  have hL : (fun w : Ω × (ℕ → ℕ) => fun t =>
      taggedSidePopulation (taggedPath α x (ξ w.1) (ζ w.1) w.2)
        (fun l => labelBirthTime α x (ξ w.1) (ζ w.1) w.2 l.1 l.2)
        (fun l a => sideAgeObservation (sideFamily α x (ξ w.1) (ζ w.1) w.2 l.1 l.2, a)) t)
      =ᵐ[P] fun w => pop α x (ξ w.1) (ζ w.1) := by
    filter_upwards [hgood, ae_leafBirthTime_eq_top hc hs hα hx h hP hη,
      ae_leafAncestor_birthTime_ne_top h hP] with w hw hl hfin
    have he (n j : ℕ) (a : ℝ≥0) :=
      sideAgeObservation_eq_sideFamily (α := α) (q := p)
        (fun u => (h.isDriver u).cadlag w.1) hx.le hp₀ w.2 n j (hfin (n + 1)) (hw (n + 1)) a
    funext t
    rw [pop_eq_tagged_add_labelPopulation w.2 t (fun u => (h.isDriver u).cadlag _) hfin
      (hl.symm ▸ ENNReal.coe_lt_top)]
    unfold taggedSidePopulation
    simp_rw [he]
    congr 1
    ext S hS
    simp only [Measure.sum_apply _ hS, labelPopulationAt]
    exact ENNReal.tsum_prod'
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  have hO := ae_tsum_cellSupPower_ne_top (α := α) (x := 1) hp₀ hpr hk hkr hc.1 h
  have hQ : ∀ᵐ w ∂Q, ∀ j, (∑' u, cellSupPower p (cell α 1 (ξ (w j)) (ζ (w j)) u)) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro j
    have hmap : Q.map (fun w => w j) = μ := Measure.infinitePi_map_eval _ _
    have hoff : ∀ᵐ d ∂Q.map (fun w => w j), (∑' u, cellSupPower p (cell α 1 (ξ d) (ζ d) u)) ≠ ⊤ := by
      rw [hmap]
      exact hO
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hoff
  let a (b : B) := (upperPassage x (f b).1).toNNReal
  have hR : (fun w : B × (ℕ → Ω) => fun t => cutEveSidePopulation (f w.1).1
      (fun j z d => sideAgeObservation (pop α z (ξ (w.2 j)) (ζ (w.2 j)), d)) (a w.1) t)
      =ᵐ[ρ.prod Q] fun w t => cutEveSidePopulation (f w.1).1
        (fun j z d => pop α z (ξ (w.2 j)) (ζ (w.2 j)) d) (a w.1) t := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ] with w hw
    funext t
    unfold cutEveSidePopulation
    congr 1
    apply congrArg Measure.sum
    funext j
    split_ifs with hj
    · obtain ⟨r, hr⟩ := eveJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hj.2)
      have hz : 0 ≤ eveDaughterSize (f w.1).1 j := by
        rw [eveDaughterSize_of_rank hr]
        exact ((discountedJump_pos_iff _ _).mp hr.1).le
      exact sideAgeObservation_eq_pop_of_unit (fun u => (h.isDriver u).cadlag (w.2 j)) hp₀ (hw j) hz _
    · rfl
  exact (Measure.map_congr hL).symm.trans (hObs.trans (Measure.map_congr hR))

end GrowthFragmentationMartingales.N28
