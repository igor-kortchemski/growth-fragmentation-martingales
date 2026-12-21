/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.CutMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N6

/-- The enriched history attached to a whole driving array. -/
noncomputable def arrayPast (α x : ℝ) (t : ℝ≥0) (D : DrivingArray) (s : Iic t) : Measure (ℝ × ℕ) :=
  enrichedPop α x (fun u => (D u).1.1) (fun u => (D u).2) s.1

theorem measurable_arrayPast (α x : ℝ) (t : ℝ≥0) : Measurable (arrayPast α x t) :=
  Measurable.of_eval fun _ => measurable_enrichedPop_eval_param (x := fun _ : DrivingArray => x)
    (y := fun D u => (D u).1) (l := fun D u => (D u).2) measurable_const
    (fun u => (measurable_pi_apply u).fst) (fun u => (measurable_pi_apply u).snd) α measurable_const

private theorem arrayPast_eq_cutPast (α x : ℝ) (t : ℝ≥0) (D : DrivingArray) :
    arrayPast α x t D = cutPast α x t (D []) (fun j u => D (u ++ [j])) :=
  funext fun s => enrichedPop_eq_assemblePopulation α x D s

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem lintegral_cutRows_future (hξ : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    (d : KilledDriver) {B : Set (Iic t → Measure (ℝ × ℕ))} (hB : MeasurableSet B) :
    let ν := μ.map (drivingArray hξ)
    let N := Measure.infinitePi (fun _ : ℕ => ν)
    let b := negJumpTime (motherPath α x d)
    let z := negJumpSize (motherPath α x d)
    let H (D : ℕ → DrivingArray) := B.indicator (1 : (Iic t → Measure (ℝ × ℕ)) → ℝ≥0∞)
      (cutPast α x t d D)
    (∫⁻ D, H D * (∑' j, if (t : ℝ≥0∞) < b j then generationBirthMass α (z j) q (D j) n else 0) ∂N) =
      ∫⁻ D, H D * futureDaughterMass α x q t d ∂N := by
  classical
  let ν := μ.map (drivingArray hξ)
  let := (hξ.isDriver []).isProbabilityMeasure
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).2 inferInstance
  let N := Measure.infinitePi fun _ : ℕ => ν
  let b := negJumpTime (motherPath α x d)
  let z := negJumpSize (motherPath α x d)
  let H (D : ℕ → DrivingArray) := B.indicator (1 : (Iic t → Measure (ℝ × ℕ)) → ℝ≥0∞)
    (cutPast α x t d D)
  let F (j : ℕ) (D : ℕ → DrivingArray) :=
    H D * (if (t : ℝ≥0∞) < b j then generationBirthMass α (z j) q (D j) n else 0)
  let G (j : ℕ) (D : ℕ → DrivingArray) := H D * (if (t : ℝ≥0∞) < b j then birthWeight q (z j) else 0)
  have hH : Measurable H := (measurable_const.indicator hB).comp
    (measurable_cutPast measurable_const measurable_const measurable_id α t)
  have hF (j : ℕ) : Measurable (F j) := by
    by_cases hj : (t : ℝ≥0∞) < b j
    · simpa only [F, hj, ite_true] using hH.fun_mul
        (measurable_generationBirthMass measurable_const (measurable_pi_apply j) α q n)
    · simp [F, hj]
  have hG (j : ℕ) : Measurable (G j) := hH.fun_mul measurable_const
  change (∫⁻ D, _ ∂N) = ∫⁻ D, _ ∂N
  simp_rw [futureDaughterMass, ← ENNReal.tsum_mul_left]
  change (∫⁻ D, ∑' j, F j D ∂N) = ∫⁻ D, ∑' j, G j D ∂N
  rw [lintegral_tsum (fun j => (hF j).aemeasurable), lintegral_tsum (fun j => (hG j).aemeasurable)]
  apply tsum_congr
  intro j
  by_cases hj : (t : ℝ≥0∞) < b j
  · rw [lintegral_update_row ν j (hF j)]
    apply lintegral_congr
    intro D
    have he (U : DrivingArray) : H (Function.update D j U) = H D := by
      exact congrArg (B.indicator (1 : (Iic t → Measure (ℝ × ℕ)) → ℝ≥0∞))
        (cutPast_update_future α x t d D j U hj)
    simp only [F, G, hj, ite_true, he, Function.update_self]
    have hm : Measurable (generationBirthMass α (z j) q · n) :=
      measurable_generationBirthMass measurable_const measurable_id α q n
    rw [lintegral_const_mul _ hm, lintegral_generationBirthMass hξ hq hneg α (z j) n]
  · simp [F, G, hj]

private theorem lintegral_cutRows_past (hξ : IsCellDriving c ξ ζ μ) {q : ℝ} (α x : ℝ)
    (t : ℝ≥0) (n : ℕ) (d : KilledDriver) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {B : Set (Iic t → Measure (ℝ × ℕ))} (hB : MeasurableSet B)
    (ih : ∀ (z : ℝ), 0 < z → ∀ (s : ℝ≥0) (C : Set (Iic s → Measure (ℝ × ℕ))),
      MeasurableSet C →
        (∫⁻ U in arrayPast α z s ⁻¹' C, cutBirthMass α q f n z s U ∂μ.map (drivingArray hξ)) =
          ∫⁻ U in arrayPast α z s ⁻¹' C, cutLiveMass α q f n z s U ∂μ.map (drivingArray hξ)) :
    let ν := μ.map (drivingArray hξ)
    let N := Measure.infinitePi (fun _ : ℕ => ν)
    let b := negJumpTime (motherPath α x d)
    let z := negJumpSize (motherPath α x d)
    let H (D : ℕ → DrivingArray) := B.indicator (1 : (Iic t → Measure (ℝ × ℕ)) → ℝ≥0∞) (cutPast α x t d D)
    (∫⁻ D, H D * (∑' j, if b j ≤ (t : ℝ≥0∞) then
      cutBirthMass α q f n (z j) (t - (b j).toNNReal) (D j) else 0) ∂N) =
        ∫⁻ D, H D * (∑' j, if b j ≤ (t : ℝ≥0∞) then
          cutLiveMass α q f n (z j) (t - (b j).toNNReal) (D j) else 0) ∂N := by
  classical
  let ν := μ.map (drivingArray hξ)
  let := (hξ.isDriver []).isProbabilityMeasure
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).2 inferInstance
  let N := Measure.infinitePi fun _ : ℕ => ν
  let b := negJumpTime (motherPath α x d)
  let z := negJumpSize (motherPath α x d)
  let H (D : ℕ → DrivingArray) := B.indicator (1 : (Iic t → Measure (ℝ × ℕ)) → ℝ≥0∞)
    (cutPast α x t d D)
  let F (j : ℕ) (D : ℕ → DrivingArray) := H D * (if b j ≤ (t : ℝ≥0∞) then
    cutBirthMass α q f n (z j) (t - (b j).toNNReal) (D j) else 0)
  let G (j : ℕ) (D : ℕ → DrivingArray) := H D * (if b j ≤ (t : ℝ≥0∞) then
    cutLiveMass α q f n (z j) (t - (b j).toNNReal) (D j) else 0)
  have hH : Measurable H := (measurable_const.indicator hB).comp
    (measurable_cutPast measurable_const measurable_const measurable_id α t)
  have hF (j : ℕ) : Measurable (F j) := by
    by_cases hj : b j ≤ (t : ℝ≥0∞)
    · simpa only [F, hj, ite_true] using hH.fun_mul
        (measurable_cutBirthMass measurable_const measurable_const (measurable_pi_apply j) α q hf n)
    · simp [F, hj]
  have hG (j : ℕ) : Measurable (G j) := by
    by_cases hj : b j ≤ (t : ℝ≥0∞)
    · simpa only [G, hj, ite_true] using hH.fun_mul
        (measurable_cutLiveMass measurable_const measurable_const (measurable_pi_apply j) α q hf n)
    · simp [G, hj]
  change (∫⁻ D, _ ∂N) = ∫⁻ D, _ ∂N
  simp_rw [← ENNReal.tsum_mul_left]
  change (∫⁻ D, ∑' j, F j D ∂N) = ∫⁻ D, ∑' j, G j D ∂N
  rw [lintegral_tsum (fun j => (hF j).aemeasurable), lintegral_tsum (fun j => (hG j).aemeasurable)]
  apply tsum_congr
  intro j
  by_cases hj : b j ≤ (t : ℝ≥0∞)
  · have hz : 0 < z j := by
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hj)
      change 0 < negJumpSize (motherPath α x d) j
      rw [negJumpSize_of_rank hs]
      exact hs.1
    rw [lintegral_update_row ν j (hF j), lintegral_update_row ν j (hG j)]
    apply lintegral_congr
    intro D
    let C := replaceDaughterPast α x t d D j ⁻¹' B
    have hC : MeasurableSet C := measurable_replaceDaughterPast α x t d D j hB
    let s := t - (b j).toNNReal
    have hEq (U : DrivingArray) : H (Function.update D j U) =
        (arrayPast α (z j) s ⁻¹' C).indicator 1 U := by
      have he : replaceDaughterPast α x t d D j (arrayPast α (z j) s U) =
          cutPast α x t d (Function.update D j U) := replaceDaughterPast_eq α x t d D j U
      simp only [H, C, indicator_apply, mem_preimage, Pi.one_apply, he]
    simp only [F, G, hj, ite_true, hEq, Function.update_self]
    simp_rw [← indicator_mul_left, Pi.one_apply, one_mul, lintegral_indicator ((measurable_arrayPast α (z j) s) hC)]
    exact ih (z j) hz s C hC
  · simp [F, G, hj]

/-- The finite cut identity, jointly with every measurable event of the entire enriched
history. It retains the contribution of the post-cut descendants through the terminal
generation before applying the daughter birth-weight mean. -/
theorem lintegral_cutBirthMass_eq_cutLiveMass (hξ : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (n : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0)
    {B : Set (Iic t → Measure (ℝ × ℕ))} (hB : MeasurableSet B) :
    (∫⁻ D in arrayPast α x t ⁻¹' B, cutBirthMass α q f n x t D ∂μ.map (drivingArray hξ)) =
      ∫⁻ D in arrayPast α x t ⁻¹' B, cutLiveMass α q f n x t D ∂μ.map (drivingArray hξ) := by
  classical
  let := (hξ.isDriver []).isProbabilityMeasure
  let ν := μ.map (drivingArray hξ)
  let Q := μ.map (fun w => drivingArray hξ w [])
  let N := Measure.infinitePi fun _ : ℕ => ν
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).2 inferInstance
  have hA := measurable_drivingArray hξ
  have hW : Measurable (fun w => (drivingArray hξ w [], fun j u => drivingArray hξ w (u ++ [j]))) :=
    (hA.eval (a := [])).prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hA.eval (a := u ++ [j]))
  induction n generalizing x t with
  | zero => simp [cutBirthMass, cutLiveMass]
  | succ n ih =>
    let H (p : KilledDriver × (ℕ → DrivingArray)) := B.indicator
      (1 : (Iic t → Measure (ℝ × ℕ)) → ℝ≥0∞) (cutPast α x t p.1 p.2)
    let X (d : KilledDriver) := motherPath α x d t
    let b (d : KilledDriver) := negJumpTime (motherPath α x d)
    let z (d : KilledDriver) := negJumpSize (motherPath α x d)
    let F (p : KilledDriver × (ℕ → DrivingArray)) := H p * (liveTest f (X p.1) *
      ∑' j, if (t : ℝ≥0∞) < b p.1 j then generationBirthMass α (z p.1 j) q (p.2 j) n else 0)
    let G (p : KilledDriver × (ℕ → DrivingArray)) :=
      H p * (liveTest f (X p.1) * futureDaughterMass α x q t p.1)
    let L (p : KilledDriver × (ℕ → DrivingArray)) := H p * (liveTest f (X p.1) * birthWeight q (X p.1))
    let F' (p : KilledDriver × (ℕ → DrivingArray)) := H p * (∑' j, if b p.1 j ≤ (t : ℝ≥0∞) then
      cutBirthMass α q f n (z p.1 j) (t - (b p.1 j).toNNReal) (p.2 j) else 0)
    let L' (p : KilledDriver × (ℕ → DrivingArray)) := H p * (∑' j, if b p.1 j ≤ (t : ℝ≥0∞) then
      cutLiveMass α q f n (z p.1 j) (t - (b p.1 j).toNNReal) (p.2 j) else 0)
    have hH : Measurable H := (measurable_const.indicator hB).comp
      (measurable_cutPast measurable_const measurable_fst measurable_snd α t)
    have hX : Measurable X := measurable_motherEval α x t
    have hr (j : ℕ) := measurable_ranked_cellProcess (x := fun _ : KilledDriver => x)
      measurable_const measurable_fst measurable_snd α j
    have hD (j : ℕ) : Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have hB' (j : ℕ) : Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => b p.1 j) :=
      (hr j).1.comp measurable_fst
    have hZ (j : ℕ) : Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => z p.1 j) :=
      (hr j).2.comp measurable_fst
    have hF : Measurable F := hH.fun_mul (((measurable_liveTest hf).comp (hX.comp measurable_fst)).fun_mul
      (Measurable.tsum fun j => (measurable_generationBirthMass (hZ j) (hD j) α q n).ite
        (measurableSet_lt measurable_const (hB' j)) measurable_const))
    have hG : Measurable G := hH.fun_mul (((measurable_liveTest hf).comp (hX.comp measurable_fst)).fun_mul
      ((measurable_futureDaughterMass α x q t).comp measurable_fst))
    have hL : Measurable L := hH.fun_mul (((measurable_liveTest hf).comp (hX.comp measurable_fst)).fun_mul
      ((measurable_birthWeight q).comp (hX.comp measurable_fst)))
    have hF' : Measurable F' := hH.fun_mul (Measurable.tsum fun j =>
      (measurable_cutBirthMass (hZ j) (measurable_const.sub (hB' j).ennreal_toNNReal) (hD j) α q hf n).ite
        (measurableSet_le (hB' j) measurable_const) measurable_const)
    have hL' : Measurable L' := hH.fun_mul (Measurable.tsum fun j =>
      (measurable_cutLiveMass (hZ j) (measurable_const.sub (hB' j).ennreal_toNNReal) (hD j) α q hf n).ite
        (measurableSet_le (hB' j) measurable_const) measurable_const)
    have htransfer {J : DrivingArray → ℝ≥0∞} (hJ : Measurable J)
        {A : KilledDriver × (ℕ → DrivingArray) → ℝ≥0∞} (hA' : Measurable A)
        (he : ∀ D, J D = A (D [], fun j u => D (u ++ [j]))) :
        (∫⁻ D, J D ∂ν) = ∫⁻ p, A p ∂Q.prod N := by
      rw [lintegral_map hJ hA, ← map_root_daughterArrays hξ, lintegral_map hA' hW]
      exact lintegral_congr fun w => he (drivingArray hξ w)
    let A := arrayPast α x t ⁻¹' B
    have hAset : MeasurableSet A := (measurable_arrayPast α x t) hB
    let Fb := A.indicator (cutBirthMass α q f (n + 1) x t)
    let Lb := A.indicator (cutLiveMass α q f (n + 1) x t)
    have hFb : Measurable Fb := (measurable_cutBirthMass measurable_const measurable_const measurable_id α q hf _).indicator hAset
    have hLb : Measurable Lb := (measurable_cutLiveMass measurable_const measurable_const measurable_id α q hf _).indicator hAset
    have heF (D : DrivingArray) : Fb D =
        (F + F') (D [], fun j u => D (u ++ [j])) := by
      by_cases hD : D ∈ A
      · have hbD : cutPast α x t (D []) (fun j u => D (u ++ [j])) ∈ B :=
          (arrayPast_eq_cutPast α x t D) ▸ hD
        simp [Fb, hD, F, F', H, hbD, X, b, z, cutBirthMass]
      · have hbD : cutPast α x t (D []) (fun j u => D (u ++ [j])) ∉ B := by
          rw [← arrayPast_eq_cutPast]; exact hD
        simp [Fb, hD, F, F', H, hbD]
    have heL (D : DrivingArray) : Lb D =
        (L + L') (D [], fun j u => D (u ++ [j])) := by
      by_cases hD : D ∈ A
      · have hbD : cutPast α x t (D []) (fun j u => D (u ++ [j])) ∈ B :=
          (arrayPast_eq_cutPast α x t D) ▸ hD
        simp [Lb, hD, L, L', H, hbD, X, b, z, cutLiveMass]
      · have hbD : cutPast α x t (D []) (fun j u => D (u ++ [j])) ∉ B := by
          rw [← arrayPast_eq_cutPast]; exact hD
        simp [Lb, hD, L, L', H, hbD]
    rw [← lintegral_indicator hAset, ← lintegral_indicator hAset]
    change (∫⁻ D, Fb D ∂ν) = ∫⁻ D, Lb D ∂ν
    rw [htransfer hFb (hF.add hF') heF, htransfer hLb (hL.add hL') heL]
    simp only [Pi.add_apply, lintegral_add_left hF, lintegral_add_left hL]
    congr 1
    · calc
        _ = ∫⁻ p, G p ∂Q.prod N := by
          rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hG.aemeasurable]
          apply lintegral_congr
          intro d
          have hleft : Measurable (fun D : ℕ → DrivingArray => H (d, D) *
              (∑' j, if (t : ℝ≥0∞) < b d j then generationBirthMass α (z d j) q (D j) n else 0)) := by
            apply Measurable.fun_mul (hH.comp (measurable_const.prodMk measurable_id))
            apply Measurable.tsum
            intro j
            by_cases hj : (t : ℝ≥0∞) < b d j
            · simpa only [hj, ite_true] using
                measurable_generationBirthMass measurable_const (measurable_pi_apply j) α q n
            · simp [hj]
          have hright : Measurable (fun D : ℕ → DrivingArray => H (d, D) * futureDaughterMass α x q t d) :=
            (hH.comp (measurable_const.prodMk measurable_id)).fun_mul measurable_const
          simp only [F, G, mul_left_comm (H _) (liveTest f _)]
          rw [lintegral_const_mul _ hleft, lintegral_const_mul _ hright,
            lintegral_cutRows_future hξ hq hneg α x t n d hB]
        _ = _ := by
          rw [← map_root_daughterArrays hξ, lintegral_map hG hW, lintegral_map hL hW]
          let A' := enrichedPast α x ξ ζ t ⁻¹' B
          have hA' : MeasurableSet A' := (Measurable.of_eval fun s : Iic t =>
            (measurable_enrichedPop hξ α x).eval (a := (s : ℝ≥0))) hB
          have heH (w : Ω) : H (drivingArray hξ w [], fun j u => drivingArray hξ w (u ++ [j])) =
              A'.indicator 1 w := by
            simp only [H, ← arrayPast_eq_cutPast, indicator_apply, mem_preimage, A', Pi.one_apply]
            rfl
          have hInd (J : Ω → ℝ≥0∞) : (∫⁻ w, A'.indicator 1 w * J w ∂μ) = ∫⁻ w in A', J w ∂μ := by
            rw [← lintegral_indicator hA']
            apply lintegral_congr
            intro w
            by_cases hw : w ∈ A' <;> simp [hw]
          simp only [G, L, heH]
          rw [hInd, hInd]
          exact lintegral_futureDaughterMass_past hξ (α := α) hx hq hneg t hB hf

    · rw [lintegral_prod _ hF'.aemeasurable, lintegral_prod _ hL'.aemeasurable]
      exact lintegral_congr fun d => lintegral_cutRows_past hξ α x t n d hf hB (fun z hz s C hC => ih hz s hC)

end GrowthFragmentationMartingales.N20
