/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.ExistsAreaMeasure
public import GrowthFragmentationMartingales.Proofs.Area.LowerLimit
public import GrowthFragmentationMartingales.Proofs.Area.FiniteCut
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The area assigned to cylinders whose generation-`n` ancestor was born by the cut. -/
@[expose] noncomputable def bornAreaAtDepth (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n}, if birthTime α x y l u ≤ t then descendantMass α x q y l u else 0

private theorem measurable_birthTime_previous (h : IsCellDriving c ξ ζ μ) (α x : ℝ)
    {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable[previousFiltration h n, inferInstance] (fun w => birthTime α x (ξ w) (ζ w) u) := by
  cases n with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    subst u
    exact measurable_const
  | succ n =>
    exact (measurable_birthTime_generation h u hu).mono
      (genFiltration_le_previousFiltration h α x (Nat.lt_succ_self n)) le_rfl

theorem measurable_bornAreaAtDepth (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (fun w => bornAreaAtDepth α x q (ξ w) (ζ w) t n) :=
  Measurable.tsum fun u => (measurable_descendantMass h α x q u).ite
    (measurableSet_le ((measurable_birthTime_previous h α x u u.property.le).mono
      ((previousFiltration h).le n) le_rfl) measurable_const) measurable_const

/-- On any realized area measure, the finite-depth approximation is the sum of the cylinder masses. -/
theorem bornAreaAtDepth_eq_measure {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    {A : Measure (ℕ → ℕ)} (hA : IsAreaMeasure α x y l q A) (t : ℝ≥0) (n : ℕ) :
    bornAreaAtDepth α x q y l t n = A (bornCylinderEvent α x y l t n) := by
  classical
  rw [measure_bornCylinderEvent]
  let U := {u : {v : Ulam // v.length = n} | birthTime α x y l u ≤ t}
  let e : U ≃ {v : Ulam // v.length = n ∧ birthTime α x y l v ≤ t} :=
    { toFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  let f (u : {v : Ulam // v.length = n}) := A (leafCylinder u.val)
  change bornAreaAtDepth α x q y l t n = ∑' u : U, f u
  rw [tsum_subtype]
  unfold bornAreaAtDepth
  apply tsum_congr
  intro u
  have he : descendantMass α x q y l u = A (leafCylinder u.val) :=
    ((isAreaMeasure_iff_subtree α x q y l A).mp hA u).liminf_eq
  rw [he]
  classical
  by_cases hu : birthTime α x y l u ≤ t <;> simp [hu, U, f]

private theorem ae_descendantMass_eq_birthWeight_mul (h : IsCellDriving c ξ ζ μ) {q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 ≤ x) (α : ℝ) (u : Ulam) :
    ∀ᵐ w ∂μ, descendantMass α x q (ξ w) (ζ w) u =
      birthWeight q (initialSize α x (ξ w) (ζ w) u) *
        unitBirthLimit α q (fun v => drivingArray h w (v ++ u)) := by
  let h' := isCellDriving_subtree h u
  filter_upwards [ae_generationBirthMass_tendsto h' hq hneg α, ae_generationBirthMass_eq_genSum h' α q]
    with w hw he
  let z := initialSize α x (ξ w) (ζ w) u
  have hz : 0 ≤ z := initialSize_nonneg hx _ _ u
  have ht := (hw.2 z hz).congr (fun n => he z n)
  exact ht.liminf_eq

private theorem indepFun_previous_subtreeLimit (h : IsCellDriving c ξ ζ μ) (α q : ℝ)
    {n : ℕ} (u : Ulam) (hu : n ≤ u.length) {F : Ω → ℝ≥0∞}
    (hF : Measurable[previousFiltration h n, inferInstance] F) :
    IndepFun F (fun w => unitBirthLimit α q (fun v => drivingArray h w (v ++ u))) μ := by
  obtain ⟨G, hG, hGF⟩ := hF.exists_eq_measurable_comp
  let S : Set Ulam := {v | v.length < n}
  let T : Set Ulam := {v | n ≤ v.length}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun v hv hv' => (show v.length < n from hv).not_ge (show n ≤ v.length from hv')
  have hI := (iIndepFun_drivingArray h).indepFun_set S T hd
    (fun v => (measurable_drivingArray h).eval (a := v))
  let J (d : T → KilledDriver) : DrivingArray := fun v => d ⟨v ++ u, by change n ≤ (v ++ u).length; simp only [List.length_append]; omega⟩
  have hJ : Measurable J := Measurable.of_eval fun v => measurable_pi_apply _
  rw [hGF]
  exact hI.comp hG ((measurable_unitBirthLimit α q).comp hJ)

/-- The expected area of the born cylinders at one depth equals the expected birth weight at
 that depth, even after restricting to an event determined by the preceding driver rows. -/
theorem setLIntegral_bornAreaAtDepth_eq_birthMass (h : IsCellDriving c ξ ζ μ) {m p α x : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (t : ℝ≥0) (n : ℕ)
    {s : Set Ω} (hs : MeasurableSet[previousFiltration h n] s) :
    (∫⁻ w in s, bornAreaAtDepth α x m (ξ w) (ζ w) t n ∂μ) =
      ∫⁻ w in s, bornBirthMass α x m (ξ w) (ζ w) t n ∂μ := by
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hS : MeasurableSet s := (previousFiltration h).le n _ hs
  let a (u : {v : Ulam // v.length = n}) (w : Ω) :=
    if birthTime α x (ξ w) (ζ w) u ≤ t then birthWeight m (initialSize α x (ξ w) (ζ w) u) else 0
  let W (u : Ulam) (w : Ω) := unitBirthLimit α m (fun v => drivingArray h w (v ++ u))
  have ha₁ (u : {v : Ulam // v.length = n}) : Measurable[previousFiltration h n, _] (a u) :=
    ((measurable_birthWeight m).comp (measurable_initialSize_previousFiltration h α x u u.property.le)).ite
      (measurableSet_le (measurable_birthTime_previous h α x u u.property.le) measurable_const) measurable_const
  have ha₂ (u : {v : Ulam // v.length = n}) : Measurable (a u) :=
    (ha₁ u).mono ((previousFiltration h).le n) le_rfl
  have hW (u : Ulam) : Measurable (W u) := (measurable_unitBirthLimit α m).comp
    (Measurable.of_eval fun v => (measurable_drivingArray h).eval (a := v ++ u))
  have hmean (u : Ulam) : (∫⁻ w, W u w ∂μ) = 1 := by
    let h' := isCellDriving_subtree h u
    have he : W u =ᵐ[μ] fun w => genLimit α 1 (fun v => ξ w (v ++ u)) (fun v => ζ w (v ++ u)) m := by
      filter_upwards [ae_generationBirthMass_eq_genSum h' α m] with w hw
      change liminf (generationBirthMass α 1 m (drivingArray h' w)) atTop = _
      rw [← liminf_nat_add (generationBirthMass α 1 m (drivingArray h' w)) 1]
      exact congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop) (funext fun n => hw 1 (n + 1))
    rw [lintegral_congr_ae he, lintegral_genLimit_lower h' ha hm zero_lt_one, Real.one_rpow, ENNReal.ofReal_one]
  have he (u : {v : Ulam // v.length = n}) :
      (∫⁻ w in s, a u w * W u w ∂μ) = ∫⁻ w in s, a u w ∂μ := by
    have hI := indepFun_previous_subtreeLimit h α m u u.property.ge ((ha₁ u).indicator hs)
    rw [← lintegral_indicator hS, ← lintegral_indicator hS]
    simp_rw [indicator_mul_left]
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' ((ha₂ u).indicator hS).aemeasurable
      (hW u).aemeasurable hI, hmean, mul_one]
  calc
    _ = ∫⁻ w in s, ∑' u, a u w * W u w ∂μ := by
      apply lintegral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [ae_all_iff.mpr (ae_descendantMass_eq_birthWeight_mul h hroot ha.1 hx.le α)] with w hw
      unfold bornAreaAtDepth
      exact tsum_congr fun u => by by_cases hu : birthTime α x (ξ w) (ζ w) u ≤ t <;> simp [a, W, hu, hw]
    _ = ∑' u, ∫⁻ w in s, a u w * W u w ∂μ :=
      lintegral_tsum (f := fun u w => a u w * W u w) (fun u => ((ha₂ u).mul (hW u)).aemeasurable)
    _ = ∑' u, ∫⁻ w in s, a u w ∂μ := tsum_congr he
    _ = ∫⁻ w in s, ∑' u, a u w ∂μ := (lintegral_tsum (fun u => (ha₂ u).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x m)] with w hw
      unfold bornBirthMass
      exact tsum_congr fun u => by simp only [a, hw u.val]

end GrowthFragmentationMartingales.N26
