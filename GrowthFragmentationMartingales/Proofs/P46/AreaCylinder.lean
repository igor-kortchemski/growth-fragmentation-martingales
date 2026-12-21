/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P46.GenerationBound
public import GrowthFragmentationMartingales.Proofs.P46.MeanLimit
public import GrowthFragmentationMartingales.Proofs.P41.Cylinders
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.N20

open N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Drivers at depths strictly below the specified generation. -/
abbrev PriorDrivers (k : ℕ) := {v : Ulam // v.length < k} → KilledDriver

noncomputable def priorDrivers (h : IsCellDriving c ξ ζ μ) (k : ℕ) (w : Ω) : PriorDrivers k :=
  fun i => drivingArray h w i

private theorem measurable_priorDrivers (h : IsCellDriving c ξ ζ μ) (k : ℕ) :
    Measurable (priorDrivers h k) :=
  Measurable.of_eval fun i => (measurable_drivingArray h).eval (a := (i : Ulam))

private noncomputable def extendPrior {k : ℕ} (a : PriorDrivers k) (v : Ulam) : KilledDriver :=
  if hv : v.length < k then a ⟨v, hv⟩ else (⟨0, IsCadlag.const⟩, 0)

private theorem measurable_extendPrior (k : ℕ) :
    Measurable (extendPrior (k := k)) :=
  Measurable.of_eval fun v => by
    by_cases hv : v.length < k
    · simpa only [extendPrior, dite_eq_left hv] using
        (measurable_pi_apply (⟨v, hv⟩ : {v : Ulam // v.length < k}))
    · simpa only [extendPrior, dite_eq_right hv] using
        (measurable_const (a := ((⟨0, IsCadlag.const⟩, 0) : KilledDriver)) :
          Measurable (fun _ : PriorDrivers k => ((⟨0, IsCadlag.const⟩, 0) : KilledDriver)))

private theorem cell_congr_prefix (α x : ℝ) {k : ℕ} {D E : DrivingArray}
    (hDE : ∀ v : Ulam, v.length < k → D v = E v) (v : Ulam) (hv : v.length < k) :
    cell α x (fun u => (D u).1.1) (fun u => (D u).2) v =
      cell α x (fun u => (E u).1.1) (fun u => (E u).2) v := by
  induction v with
  | nil => simp only [cell, hDE [] hv]
  | cons j u ih =>
    rw [cell, cell, ih (Nat.lt_of_succ_lt hv), hDE (j :: u) hv]

private theorem initialSize_prior (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) (w : Ω) :
    initialSize α x (fun v => (extendPrior (priorDrivers h u.length w) v).1.1)
        (fun v => (extendPrior (priorDrivers h u.length w) v).2) u =
      initialSize α x (ξ w) (ζ w) u := by
  cases u with
  | nil => rfl
  | cons j u =>
    simp only [initialSize]
    congr 1
    exact cell_congr_prefix α x (E := drivingArray h w)
      (fun v hv => dite_eq_left hv) u (Nat.lt_succ_self _)

theorem genFiltration_le_priorDrivers (h : IsCellDriving c ξ ζ μ) (α x : ℝ)
    {k n : ℕ} (hn : n < k) :
    genFiltration α x ξ ζ n ≤ MeasurableSpace.comap (priorDrivers h k) inferInstance := by
  apply iSup₂_le
  intro u hu
  apply iSup_le
  intro s
  let F (a : PriorDrivers k) :=
    cell α x (fun v => (extendPrior a v).1.1) (fun v => (extendPrior a v).2) u s
  have he : F = fun a => cellProcess α
      (initialSize α x (fun v => (extendPrior a v).1.1) (fun v => (extendPrior a v).2) u)
      (extendPrior a u).1.1 (extendPrior a u).2 s := by cases u <;> rfl
  have hF : Measurable F := by
    rw [he]
    exact measurable_cellProcess_eval
      (measurable_initialSize_array measurable_const (measurable_extendPrior k) α u)
      ((measurable_extendPrior k).eval (a := u)).fst
      ((measurable_extendPrior k).eval (a := u)).snd measurable_const α
  have heq : (fun w => cell α x (ξ w) (ζ w) u s) = F ∘ priorDrivers h k := by
    funext w
    exact congrFun (cell_congr_prefix α x (D := drivingArray h w)
      (E := extendPrior (priorDrivers h k w))
      (fun v hv => by rw [extendPrior, dite_eq_left hv]; rfl) u (hu.trans_lt hn)) s
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hF.comap_le

private theorem indepFun_prior_subtree (h : IsCellDriving c ξ ζ μ) (u : Ulam) :
    IndepFun (priorDrivers h u.length) (fun w v => drivingArray h w (v ++ u)) μ := by
  let S : Set Ulam := {v | v.length < u.length}
  let T : Set Ulam := range (fun v : Ulam => v ++ u)
  have hST : Disjoint S T := Set.disjoint_left.mpr fun _ hv hT => by
    obtain ⟨v, rfl⟩ := hT
    exact (not_lt_of_ge (by simp : u.length ≤ (v ++ u).length)) hv
  have hI := iIndepFun.indepFun_set S T hST (iIndepFun_drivingArray h)
    (fun v => (measurable_drivingArray h).eval (a := v))
  let E (a : T → KilledDriver) : DrivingArray := fun v => a ⟨v ++ u, mem_range_self v⟩
  have hE : Measurable E := Measurable.of_eval fun _ => measurable_pi_apply _
  exact hI.comp measurable_id hE

/-- Descendant birth mass at depth n within the subtree at u, computed from its starting
size and its array of drivers. -/
noncomputable def subtreeBirthMass (h : IsCellDriving c ξ ζ μ) (α x q : ℝ)
    (u : Ulam) (n : ℕ) (w : Ω) : ℝ≥0∞ :=
  generationBirthMass α (initialSize α x (ξ w) (ζ w) u) q
    (fun v => drivingArray h w (v ++ u)) n

theorem measurable_subtreeBirthMass (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (u : Ulam) (n : ℕ) :
    Measurable (subtreeBirthMass h α x q u n) :=
  measurable_generationBirthMass (measurable_initialSize h α x u)
    (Measurable.of_eval fun v => (measurable_drivingArray h).eval (a := v ++ u)) α q n

private theorem setLIntegral_of_independent
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] [IsProbabilityMeasure μ]
    {U : Ω → E} {V : Ω → F} (hU : Measurable U) (hV : Measurable V) (hI : IndepFun U V μ)
    {G : E × F → ℝ≥0∞} (hG : Measurable G) {g : E → ℝ≥0∞} (hg : Measurable g)
    (hmean : ∀ a, (∫⁻ b, G (a, b) ∂μ.map V) = g a)
    {S : Set E} (hS : MeasurableSet S) :
    (∫⁻ w in U ⁻¹' S, G (U w, V w) ∂μ) = ∫⁻ w in U ⁻¹' S, g (U w) ∂μ := by
  let L := (Prod.fst ⁻¹' S).indicator G
  have hL : Measurable L := hG.indicator (measurable_fst hS)
  calc
    _ = ∫⁻ w, L (U w, V w) ∂μ := by
      rw [← lintegral_indicator (hU hS)]
      apply lintegral_congr
      intro w
      by_cases hw : U w ∈ S <;> simp [L, hw]
    _ = ∫⁻ a, L a ∂(μ.map U).prod (μ.map V) := by
      rw [← hI.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable,
        lintegral_map hL (hU.prodMk hV)]
    _ = ∫⁻ a, S.indicator g a ∂μ.map U := by
      rw [lintegral_prod _ hL.aemeasurable]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ S
      · have hb (b : F) : L (a, b) = G (a, b) :=
          indicator_of_mem (show (a, b) ∈ Prod.fst ⁻¹' S from ha) _
        simp_rw [hb, indicator_of_mem ha, hmean]
      · simp [L, ha]
    _ = _ := by
      rw [lintegral_map (hg.indicator hS) hU, ← lintegral_indicator (hU hS)]
      apply lintegral_congr
      intro w
      by_cases hw : U w ∈ S <;> simp [hw]

/-- Integrating a descendant birth sum over a prior event gives the birth weight of its root. -/
theorem setLIntegral_subtreeBirthMass (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α x : ℝ) (u : Ulam) (n : ℕ)
    {Γ : Set Ω} (hΓ : MeasurableSet[MeasurableSpace.comap (priorDrivers h u.length) inferInstance] Γ) :
    (∫⁻ w in Γ, subtreeBirthMass h α x q u n w ∂μ) =
      ∫⁻ w in Γ, birthWeight q (initialSize α x (ξ w) (ζ w) u) ∂μ := by
  let := (h.isDriver []).isProbabilityMeasure
  obtain ⟨S, hS, hΓ'⟩ := MeasurableSpace.measurableSet_comap.mp hΓ
  let U := priorDrivers h u.length
  let V (w : Ω) : DrivingArray := fun v => drivingArray h w (v ++ u)
  have hU : Measurable U := measurable_priorDrivers h u.length
  have hV : Measurable V := Measurable.of_eval fun v => (measurable_drivingArray h).eval (a := v ++ u)
  let Z (a : PriorDrivers u.length) : ℝ :=
    initialSize α x (fun v => (extendPrior a v).1.1) (fun v => (extendPrior a v).2) u
  have hZ : Measurable Z :=
    measurable_initialSize_array measurable_const (measurable_extendPrior u.length) α u
  let G (a : PriorDrivers u.length × DrivingArray) : ℝ≥0∞ :=
    generationBirthMass α (Z a.1) q a.2 n
  let g (a : PriorDrivers u.length) : ℝ≥0∞ := birthWeight q (Z a)
  have hG : Measurable G :=
    measurable_generationBirthMass (hZ.comp measurable_fst) measurable_snd α q n
  have hg : Measurable g := (measurable_birthWeight q).comp hZ
  have hmean (a : PriorDrivers u.length) : (∫⁻ D, G (a, D) ∂μ.map V) = g a :=
    lintegral_generationBirthMass (isCellDriving_subtree h u) hq hneg α (Z a) n
  rw [← hΓ']
  calc
    _ = ∫⁻ w in U ⁻¹' S, G (U w, V w) ∂μ := by
      apply lintegral_congr
      intro w
      have hz : Z (U w) = initialSize α x (ξ w) (ζ w) u := initialSize_prior h α x u w
      change generationBirthMass α _ q (V w) n = generationBirthMass α (Z (U w)) q (V w) n
      rw [hz]
    _ = ∫⁻ w in U ⁻¹' S, g (U w) ∂μ :=
      setLIntegral_of_independent hU hV (indepFun_prior_subtree h u) hG hg hmean hS
    _ = _ := lintegral_congr fun w => congrArg (birthWeight q) (initialSize_prior h α x u w)

private noncomputable def appendAncestor (u : Ulam) (n : ℕ) :
    {v : Ulam // v.length = n} ≃ {v : Ulam // v.length = n + u.length ∧ IsAncestor u v} :=
  Equiv.ofBijective (fun v => ⟨v.val ++ u, by simp [v.property], ⟨v.val, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (List.append_cancel_right (congrArg Subtype.val h)), by
      intro v
      obtain ⟨z, hz⟩ := v.property.2
      have hlen := v.property.1
      rw [← hz, List.length_append] at hlen
      exact ⟨⟨z, Nat.add_right_cancel hlen⟩, Subtype.ext hz⟩⟩

private theorem subtreeBirthMass_eq (h : IsCellDriving c ξ ζ μ) (α x q : ℝ)
    (u : Ulam) (n : ℕ) (w : Ω) :
    subtreeBirthMass h α x q u n w =
      ∑' v : {v : Ulam // v.length = n + u.length ∧ IsAncestor u v},
        birthWeight q (initialSize α x (ξ w) (ζ w) v) := by
  rw [← (appendAncestor u n).tsum_eq]
  unfold subtreeBirthMass generationBirthMass
  apply tsum_congr
  intro v
  change _ = birthWeight q (initialSize α x (ξ w) (ζ w) (v.val ++ u))
  rw [initialSize_subtree]
  rfl

private theorem subtreeBirthMass_le (h : IsCellDriving c ξ ζ μ) (α x q : ℝ)
    (u : Ulam) (n : ℕ) (w : Ω) :
    subtreeBirthMass h α x q u n w ≤ generationBirthMass α x q (drivingArray h w) (n + u.length) := by
  rw [subtreeBirthMass_eq]
  let e (v : {v : Ulam // v.length = n + u.length ∧ IsAncestor u v}) :
      {v : Ulam // v.length = n + u.length} := ⟨v.val, v.property.1⟩
  have he : Function.Injective e := fun _ _ h' => Subtype.ext (congrArg (fun v : {v : Ulam // v.length = n + u.length} => v.val) h')
  exact ENNReal.tsum_comp_le_tsum_of_injective he
    (fun v => birthWeight q (initialSize α x (ξ w) (ζ w) v))

/-- The area of a cylinder has conditional mean equal to the birth weight of its root. -/
theorem setLIntegral_area_leafCylinder (h : IsCellDriving c ξ ζ μ) {q wp : ℝ}
    (had : c.IsAdmissible wp) (hlo : c.IsLowerRoot q wp) {α x : ℝ}
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w))
    (u : Ulam) {Γ : Set Ω}
    (hΓ : MeasurableSet[MeasurableSpace.comap (priorDrivers h u.length) inferInstance] Γ) :
    (∫⁻ w in Γ, A w (leafCylinder u) ∂μ) =
      ∫⁻ w in Γ, birthWeight q (initialSize α x (ξ w) (ζ w) u) ∂μ := by
  let := (h.isDriver []).isProbabilityMeasure
  obtain ⟨p, hp, C, hC, hbound⟩ := generationBirthMass_uniform_moment h had hlo α
  have hroot : c.IsRoot q := ⟨hlo.1.le, hlo.2.2.1⟩
  refine lintegral_eq_of_uniform_moment hp
    (M := C * birthWeight (q * p) x)
    (ENNReal.mul_ne_top hC (by unfold birthWeight; split <;> simp))
    (measurable_subtreeBirthMass h α x q u) (fun n => setLIntegral_subtreeBirthMass h hroot had.1 α x u n hΓ)
    (fun n => ?_) ?_
  · calc
      _ ≤ ∫⁻ w, generationBirthMass α x q (drivingArray h w) (n + u.length) ^ p ∂μ :=
        lintegral_mono' Measure.restrict_le_self fun w =>
          ENNReal.rpow_le_rpow (subtreeBirthMass_le h α x q u n w) (zero_lt_one.trans hp).le
      _ ≤ _ := by
        have htest : Measurable (fun D => generationBirthMass α x q D (n + u.length) ^ p) :=
          (measurable_generationBirthMass measurable_const measurable_id α q (n + u.length)).pow_const p
        rw [← lintegral_map htest (measurable_drivingArray h)]
        exact hbound x (n + u.length)
  · apply ae_restrict_of_ae
    have hz := ae_all_iff.mpr (ae_birthWeight_cell_zero h α x q)
    filter_upwards [hA, hz] with w hw hwz
    have hshift : Tendsto (fun n : ℕ => n + u.length) atTop atTop :=
      tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun n hn => hn.trans (Nat.le_add_right _ _)⟩
    unfold leafCylinder
    refine ((hw u).comp hshift).congr fun n => ?_
    rw [subtreeBirthMass_eq]
    exact tsum_congr fun v => hwz v

/-- The mean total area is the initial birth weight. -/
theorem lintegral_area_univ (h : IsCellDriving c ξ ζ μ) {q wp : ℝ}
    (had : c.IsAdmissible wp) (hlo : c.IsLowerRoot q wp) {α x : ℝ} (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w)) :
    (∫⁻ w, A w univ ∂μ) = ENNReal.ofReal (x ^ q) := by
  let := (h.isDriver []).isProbabilityMeasure
  have he := setLIntegral_area_leafCylinder h had hlo hA [] (Γ := univ) MeasurableSet.univ
  simpa [leafCylinder, leafAncestor, initialSize, birthWeight, hx] using he

/-- Area-tilting gives the same genealogical cylinders as tilting by the lower-root martingale. -/
theorem isTiltedLaw_of_isAreaTiltedLaw (h : IsCellDriving c ξ ζ μ) {q wp : ℝ}
    (had : c.IsAdmissible wp) (hlo : c.IsLowerRoot q wp) {α x : ℝ}
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) q (A w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw x μ q A P) :
    IsTiltedLaw α x ξ ζ μ q P := by
  intro n Γ hΓ u hu
  have hΓ' := genFiltration_le_priorDrivers h α x (k := u.length) (n := n) (by omega) Γ hΓ
  have hset : {ℓ | leafAncestor ℓ (n + 1) = u} = leafCylinder u := by rw [← hu, leafCylinder]
  rw [hset, hP Γ (genFiltration_le h α x n Γ hΓ) (leafCylinder u) (measurableSet_leafCylinder u),
    setLIntegral_area_leafCylinder h had hlo hA u hΓ']
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae ((ae_birthWeight_cell_zero h α x q u).mono fun _ hw => hw.symm))

end GrowthFragmentationMartingales.N20
