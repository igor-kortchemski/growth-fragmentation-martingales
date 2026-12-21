/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import GrowthFragmentationMartingales.Proofs.S42.EntranceRestart
public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.T42.TaggedLaw
public import GrowthFragmentationMartingales.Proofs.T42.TiltedMassKernel

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N5 N17 N21

private theorem genFiltration_unit_le {Ω : Type*} [MeasurableSpace Ω]
    {α x : ℝ} (hx : 0 < x) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) :
    genFiltration α 1 ξ ζ n ≤ genFiltration α x ξ ζ n := by
  apply iSup₂_le
  intro u hu
  apply iSup_le
  intro t
  apply Measurable.comap_le
  have hd : 0 < (x ^ α).toNNReal := scale_pos α hx
  have he (w : Ω) : cell α 1 (ξ w) (ζ w) u t =
      x⁻¹ * cell α x (ξ w) (ζ w) u (t / (x ^ α).toNNReal) := by
    have hh := congrFun (cell_scale α hx 1 (ξ w) (ζ w) u) (t / (x ^ α).toNNReal)
    rw [mul_one, mul_div_cancel₀ _ hd.ne'] at hh
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  simp_rw [he]
  exact (measurable_cell_eval_generation hu (t / (x ^ α).toNNReal)).const_mul _

/-- At fixed drivers, a tilt at any positive starting size is also the unit tilt. -/
theorem isTiltedLaw_unit_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {α x ω : ℝ} (hx : 0 < x) {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} (h : IsCellDriving c ξ ζ μ)
    (hP : IsTiltedLaw α x ξ ζ μ ω P) :
    IsTiltedLaw α 1 ξ ζ μ ω P := by
  classical
  intro n A hA u hu
  rw [hP n A (genFiltration_unit_le hx ξ ζ n A hA) u hu]
  change ENNReal.ofReal (x ^ (-ω)) * (∫⁻ w in A,
    N20.birthWeight ω (cell α x (ξ w) (ζ w) u 0) ∂μ) =
    ENNReal.ofReal ((1 : ℝ) ^ (-ω)) * (∫⁻ w in A,
      N20.birthWeight ω (cell α 1 (ξ w) (ζ w) u 0) ∂μ)
  have he (w : Ω) : cell α x (ξ w) (ζ w) u 0 = x * cell α 1 (ξ w) (ζ w) u 0 := by
    have hh := congrFun (cell_scale α hx 1 (ξ w) (ζ w) u) 0
    simpa only [mul_one, mul_zero] using hh
  simp_rw [he, birthWeight_mul_mass hx ω]
  have hm : Measurable (fun w => N20.birthWeight ω (cell α 1 (ξ w) (ζ w) u 0)) := (N20.measurable_birthWeight ω).comp (N20.measurable_cell_eval h α 1 u 0)
  rw [lintegral_const_mul _ hm, ← mul_assoc, Real.rpow_neg hx.le,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx ω),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx ω)).ne'
      ENNReal.ofReal_ne_top]
  simp

/-- Scale both coordinates of the tagged path in the same time parameter. -/
theorem taggedPath_scale {α x : ℝ} (hx : 0 < x) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (t : ℝ≥0) :
    taggedPath α x y l ℓ t =
      (x * (taggedPath α 1 y l ℓ ((x ^ α).toNNReal * t)).1,
        (taggedPath α 1 y l ℓ ((x ^ α).toNNReal * t)).2) := by
  let d := (x ^ α).toNNReal
  have hd := scale_pos α hx
  have hdn : (d : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hd.ne'
  have hb (n : ℕ) : (d : ℝ≥0∞) * birthTime α x y l (leafAncestor ℓ n) =
      birthTime α 1 y l (leafAncestor ℓ n) := by
    simpa only [mul_one] using birthTime_scale α hx 1 y l (leafAncestor ℓ n)
  have hl : (d : ℝ≥0∞) * leafBirthTime α x y l ℓ = leafBirthTime α 1 y l ℓ := by
    unfold leafBirthTime
    rw [ENNReal.mul_iSup]
    simp only [hb]
  have hlt : ((d * t : ℝ≥0) : ℝ≥0∞) < leafBirthTime α 1 y l ℓ ↔
      (t : ℝ≥0∞) < leafBirthTime α x y l ℓ := by
    rw [← hl, ENNReal.coe_mul, ENNReal.mul_lt_mul_iff_right hdn ENNReal.coe_ne_top]
  by_cases h : (t : ℝ≥0∞) < leafBirthTime α x y l ℓ
  · obtain ⟨n, hn, hn'⟩ := exists_birthInterval_of_lt_leafBirthTime h
    have h₁ : birthTime α 1 y l (leafAncestor ℓ n) ≤ (d * t : ℝ≥0) := by
      rw [← hb, ENNReal.coe_mul]
      exact mul_le_mul_right hn _
    have h₂ : ((d * t : ℝ≥0) : ℝ≥0∞) < birthTime α 1 y l (leafAncestor ℓ (n + 1)) := by
      rw [← hb, ENNReal.coe_mul, ENNReal.mul_lt_mul_iff_right hdn ENNReal.coe_ne_top]
      exact hn'
    rw [taggedPath_eq_of_birthInterval hn hn', taggedPath_eq_of_birthInterval h₁ h₂]
    simpa only [mul_one] using congrArg (fun z => (z, n)) (cellAt_scale α hx 1 y l (leafAncestor ℓ n) t)
  · have h' := mt hlt.mp h
    change taggedPath α x y l ℓ t =
      (x * (taggedPath α 1 y l ℓ (d * t)).1, (taggedPath α 1 y l ℓ (d * t)).2)
    simp only [taggedPath, ite_eq_right h, ite_eq_right h', mul_zero]

private theorem spinePath_fst (α : ℝ) (η : Path) (N : ℝ≥0 → ℕ) (t : ℝ≥0) :
    (spinePath α η N t).1 = cellProcess α 1 η ⊤ t := by
  by_cases h : (t : ℝ≥0∞) < lampertiTotal α η ⊤
  · rw [spinePath, ite_eq_left h]
  · have h' : ¬ ENNReal.ofReal (t * (1 : ℝ) ^ α) < lampertiTotal α η ⊤ := by
      rwa [Real.one_rpow, mul_one, ENNReal.ofReal_coe_nnreal]
    rw [spinePath, ite_eq_right h, cellProcess, ite_eq_right (fun k => h' k.2)]

/-- The mass of a tagged path starting at a positive mass has the corresponding
positive-start Lamperti law. -/
theorem map_taggedMass_eq_cellProcess {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure A} {c : Characteristics} {ω α x : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : A → Path} {N : A → ℝ≥0 → ℕ}
    (hc : c.IsAdmissible ω) (hx : 0 < x)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hη : IsMarkedDriver c ω η N ν) :
    P.map (fun p t => (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1) =
      ν.map (fun a => cellProcess α x (η a) ⊤) := by
  classical
  let d := (x ^ α).toNNReal
  let F (g : ℝ≥0 → ℝ × ℕ) : Path := fun t => x * (g (d * t)).1
  have hF : Measurable F := Measurable.of_eval fun t =>
    (measurable_pi_apply (d * t)).fst.const_mul x
  have h₁ : (fun p : Ω × (ℕ → ℕ) => fun t => (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1) =
      F ∘ (fun p => taggedPath α 1 (ξ p.1) (ζ p.1) p.2) := by
    funext p t
    exact congrArg Prod.fst (taggedPath_scale hx _ _ _ t)
  have h₂ : (fun a : A => cellProcess α x (η a) ⊤) =
      F ∘ (fun a => spinePath α (η a) (N a)) := by
    funext a t
    simp only [Function.comp_apply, F, spinePath_fst]
    simpa only [mul_one] using cellProcess_scale α hx 1 (η a) ⊤ t
  rw [h₁, h₂]
  ext B hB
  have hG : Measurable ((F ⁻¹' B).indicator (1 : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞)) :=
    measurable_const.indicator (hF hB)
  have he := lintegral_taggedPath_eq_spinePath hc h (isTiltedLaw_unit_of_pos hx h hP) hη hG
  rw [Measure.map_apply (hF.comp (measurable_taggedPath h)) hB,
    Measure.map_apply (hF.comp (measurable_spinePath hη α)) hB,
    ← lintegral_indicator_one ((hF.comp (measurable_taggedPath h)) hB),
    ← lintegral_indicator_one ((hF.comp (measurable_spinePath hη α)) hB)]
  exact he

/-- The restarted entrance mass has the same path law as the tagged mass. -/
theorem map_taggedMass_eq_entranceRestart {Ω A B : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure A} {ρ : Measure B} {c c' : Characteristics} {ω α x : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : A → Path} {N : A → ℝ≥0 → ℕ} {Z : B → Path}
    (hc : c.IsAdmissible ω) (hn : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    (hα : α < 0) (hx : 0 < x)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hη : IsMarkedDriver c ω η N ν) (hZ : IsEntranceLaw c' α Z ρ) :
    P.map (fun p t => (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1) =
      ρ.map (fun w t => Z w ((upperPassage x (Z w)).toNNReal + t)) := by
  let hy := N13.isDriver_of_isMarkedDriver hc.2.2.2.1 hs hη
  rw [map_taggedMass_eq_cellProcess hc hx h hP hη,
    map_entrance_restart hc hs hα hx hy (spineNonLattice_of_levy_Ioi_eq_zero hc hn _ hs _ _ _ _ hy)
      (ae_signedJump_nonpos_of_shift hc hn hs hy) hZ]

/-- At the upper root the tagged cell never reaches its cemetery state. -/
theorem ae_leafBirthTime_eq_top {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure A} {c c' : Characteristics} {ω α x : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {P : Measure (Ω × (ℕ → ℕ))}
    {η : A → Path} {N : A → ℝ≥0 → ℕ}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hα : α < 0) (hx : 0 < x)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hη : IsMarkedDriver c ω η N ν) :
    ∀ᵐ p ∂P, leafBirthTime α x (ξ p.1) (ζ p.1) p.2 = ⊤ := by
  let hy := N13.isDriver_of_isMarkedDriver hc.2.2.2.1 hs hη
  let T (p : Ω × (ℕ → ℕ)) : Path := fun t => (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1
  let E (a : A) := cellProcess α x (η a) ⊤
  have hT : Measurable T := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp (measurable_taggedPath h)).fst
  have hE : Measurable E := Measurable.of_eval fun t =>
    N17.measurable_cellProcess_top (N4.measurable_driverPath hy) measurable_const (fun _ => hx)
      measurable_const α
  have hpos : ∀ᵐ a ∂ν, ∀ n : ℕ, 0 < E a n := by
    filter_upwards [shifted_driver_tendsto_atTop hc hs hy] with a ha n
    exact (cellProcess_pos_iff (hy.cadlag a) hx _).mpr (by
      have ht : lampertiTotal α (η a) ⊤ = ⊤ := by
        simpa only [neg_neg] using lampertiTotal_eq_top_of_tendsto (neg_nonneg.mpr hα.le) ha.2
      rw [ht]
      exact ENNReal.coe_lt_top)
  have hmeas : MeasurableSet {f : Path | ∀ n : ℕ, 0 < f n} := by
    rw [show {f : Path | ∀ n : ℕ, 0 < f n} = ⋂ n : ℕ, {f | 0 < f n} by ext f; simp]
    exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_pi_apply _)
  have hpos' := (ae_map_iff hE.aemeasurable hmeas).mpr hpos
  rw [← map_taggedMass_eq_cellProcess hc hx h hP hη] at hpos'
  filter_upwards [(ae_map_iff hT.aemeasurable hmeas).mp hpos'] with p hp
  by_contra ht
  obtain ⟨n, hn⟩ := exists_nat_gt (leafBirthTime α x (ξ p.1) (ζ p.1) p.2).toNNReal
  have hnc : leafBirthTime α x (ξ p.1) (ζ p.1) p.2 ≤ (n : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal ht, ← ENNReal.coe_natCast]
    exact ENNReal.coe_le_coe.mpr hn.le
  have hnc' : leafBirthTime α x (ξ p.1) (ζ p.1) p.2 ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
    rwa [ENNReal.coe_natCast]
  have hzero : T p n = 0 := by
    unfold T
    rw [taggedPath, ite_eq_right (not_lt_of_ge hnc')]
  exact (hp n).ne' hzero

end GrowthFragmentationMartingales.N28
