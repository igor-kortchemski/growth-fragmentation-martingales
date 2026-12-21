/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.AbsorbedSiblingLaw

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.T68 GrowthFragmentationMartingales.T68R
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

local instance : MeasurableSingletonClass Unit := ⟨fun u => by
  have he : ({u} : Set Unit) = univ := eq_univ_of_forall (fun v => Subsingleton.elim v u)
  rw [he]
  exact MeasurableSet.univ⟩

local instance {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) :=
  ⟨fun a => by cases a <;> simp [measurableSet_sum_iff, preimage, Set.ofPred_eq_eq_singleton]⟩

private theorem measure_map_seed_restore {V W E : Type*}
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace E]
    {σ : Measure V} {ν : Measure W} {X : V → W} (hX : MeasurePreserving X σ ν)
    {f : W → E} (hf : AEMeasurable f ν) {R : E → E} (hR : Measurable R)
    {C : Set E} (hC : MeasurableSet C) :
    (σ.map (fun v => R (f (X v)))) C = (ν.map f) (R ⁻¹' C) := by
  have hf' : AEMeasurable f (σ.map X) := hX.map_eq.symm ▸ hf
  change (σ.map (R ∘ f ∘ X)) C = _
  rw [← hR.aemeasurable.map_map_of_aemeasurable (hf'.comp_measurable hX.measurable),
    ← hf'.map_map_of_aemeasurable hX.measurable.aemeasurable,
    hX.map_eq, Measure.map_apply hR hC]

private theorem measure_empty_code_rectangle {W A E I : Type*} [Fintype I] [MeasurableSpace W]
    [MeasurableSpace E] {μ : Measure W} {H : W → A} {Y : W → I → E}
    (a : A) (e : E) (he : ∀ w, H w = a → ∀ i, Y w i = e)
    (C : I → Set E) (hC : ∀ i, MeasurableSet (C i)) :
    μ {w | H w = a ∧ ∀ i, Y w i ∈ C i} = μ (H ⁻¹' {a}) * ∏ i, (Measure.dirac e) (C i) := by
  classical
  by_cases h : ∀ i, e ∈ C i
  · have H0 : {w | H w = a ∧ ∀ i, Y w i ∈ C i} = H ⁻¹' {a} := by
      ext w
      exact ⟨And.left, fun hw => ⟨hw, fun i => (he w hw i).symm ▸ h i⟩⟩
    rw [H0]
    simp only [Measure.dirac_apply' _ (hC _), indicator_of_mem (h _), Pi.one_apply, Finset.prod_const_one, mul_one]
  · have H0 : {w | H w = a ∧ ∀ i, Y w i ∈ C i} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro w hw
      exact h (fun i => (he w hw.1 i) ▸ hw.2 i)
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [H0, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i)]
    · exact (mul_zero _).symm
    · rw [Measure.dirac_apply' _ (hC i), indicator_of_notMem hi]

/-- Pair a countable history with a conditionally independent seeded
row. The tests may use the full ambient readout of each branch. -/
theorem measurePreserving_restart_row_of_code_rectangles
    {W A E I V : Type*} [Fintype I] [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSpace V] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : Measure W} [IsProbabilityMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    {H : W → A} (hH : Measurable H) {Y : W → I → E} (hY : AEMeasurable Y μ)
    (X : A → I → V → E) (hX : ∀ a i, Measurable (X a i))
    (hrect : ∀ a (T : I → Set E), (∀ i, MeasurableSet (T i)) →
      μ {w | H w = a ∧ ∀ i, Y w i ∈ T i} =
        μ (H ⁻¹' {a}) * ∏ i, (σ.map (X a i)) (T i)) :
    MeasurePreserving (fun w : A × (I → V) => (w.1, fun i => X w.1 i (w.2 i)))
      ((μ.map H).prod (Measure.pi (fun _ : I => σ))) (μ.map (fun w => (H w, Y w))) := by
  let : Encodable A := Encodable.ofCountable A
  let Q (i : I) (a : A) := σ.map (X a i)
  let (i : I) (a : A) : IsProbabilityMeasure (Q i a) :=
    (Measure.isProbabilityMeasure_map_iff (hX a i).aemeasurable).2 inferInstance
  refine measurePreserving_selected_restart_row μ (fun _ => σ) hH hY (fun a _ => a) Q
    (fun i a => X a i) (fun i a => (hX a i).measurePreserving σ) ?_
  intro a ha
  let C := H ⁻¹' {a}
  let ρ := (μ C)⁻¹ • μ.restrict C
  have hC : MeasurableSet C := hH (measurableSet_singleton a)
  have hy : AEMeasurable Y (μ.restrict C) := hY.mono_measure Measure.restrict_le_self
  symm
  apply Measure.pi_eq
  intro T hT
  let B := univ.pi T
  have hB : MeasurableSet B := MeasurableSet.pi countable_univ fun i _ => hT i
  rw [Measure.map_apply_of_aemeasurable (hy.smul_measure (μ C)⁻¹) hB,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hC]
  have he : Y ⁻¹' B ∩ C = {w | H w = a ∧ ∀ i, Y w i ∈ T i} := by
    ext w
    simp only [mem_inter_iff, mem_preimage, B, mem_univ_pi, C, mem_singleton_iff, mem_ofPred_eq]
    exact and_comm
  change (μ C)⁻¹ * μ (Y ⁻¹' B ∩ C) = _
  rw [he, hrect a T hT, ← mul_assoc, ENNReal.inv_mul_cancel ha (measure_ne_top μ C), one_mul]

/-- Code space for a live infinite marking at the common settled
continuation of an addressed binary split. -/
abbrev InfiniteSiblingCylinder (l cutoff : ℕ) (a : List Bool) :=
  MarkedStopCylinder layerAlgorithm l id
    (fun u n j => InfiniteLayerSupport u ∧ infiniteSlot layerAlgorithm u n j)
    (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u n k)

/-- Code space for a live pointed marking at the common settled
continuation of an addressed binary split. -/
abbrev PointedSiblingCylinder (l cutoff : ℕ) (a : List Bool) :=
  MarkedStopCylinder layerAlgorithm l PMap.map
    (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
    (fun u n _ => ∃ k, SiblingContinuationStop cutoff a u.map n k)

/-- The selected infinite sibling cylinder and its ambient binary
row can be updated with independent ordinary and tagged seeds.
The empty code produces the zero row. -/
theorem exists_measurePreserving_infiniteSibling_update
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {l cutoff : ℕ} (hl : 0 < l) (a : List Bool)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    (X O : ℕ → V → BMap)
    (hX : ∀ p > 0, MeasurePreserving (X p) σ (U p))
    (hO : ∀ p > 0, MeasurePreserving (O p) σ (boltzmannLaw q p)) :
    let A := Unit ⊕ InfiniteSiblingCylinder l cutoff a
    ∃ (H : BMap → A) (update : A × (Bool → V) → A × (Bool → RetainedMarkedReadout)),
      ∃ (p : InfiniteSiblingCylinder l cutoff a → Bool → ℕ)
        (tagged : InfiniteSiblingCylinder l cutoff a → Bool → Prop)
        (restore : InfiniteSiblingCylinder l cutoff a → Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      (∀ E u, u ∈ E.val → ∀ b, p E b = siblingContinuationHalfPerim u cutoff a b) ∧
      (∀ᵐ w ∂Measure.pi (fun _ : Bool => σ), ∀ E b,
        (update (Sum.inr E, w)).2 b = restore E b
          (if tagged E b then retainedMarkedReadout l cutoff 0 0 [] (X (p E b) (w b))
           else finiteRetainedMarkedReadout l cutoff (O (p E b) (w b)))) ∧
      Measurable H ∧
      (∀ᵐ u ∂U l, ∀ E, H u = Sum.inr E ↔ u ∈ E.val) ∧
      MeasurePreserving update (((U l).map H).prod (Measure.pi (fun _ : Bool => σ)))
        ((U l).map (fun u => (H u, fun b =>
          if H u = Sum.inl () then (0, fun _ _ _ _ => false)
          else retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u))) := by
  intro A
  obtain ⟨H, hH, hc⟩ := exists_measurable_infiniteSibling_code hq hl (hU l hl) cutoff a
  choose p tagged R hpos hR hmass hrect using fun E : InfiniteSiblingCylinder l cutoff a =>
    measure_infiniteSibling_ambient_rectangle hq U hU hl E
  let μ := U l
  let : IsProbabilityMeasure μ := (hU l hl).1
  let Y (u : BMap) (b : Bool) := if H u = Sum.inl () then (0, fun _ _ _ _ => false)
    else retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u
  let Z (z : A) (b : Bool) (v : V) : RetainedMarkedReadout :=
    z.elim (fun _ => (0, fun _ _ _ _ => false)) fun E => R E b
      (if tagged E b then retainedMarkedReadout l cutoff 0 0 [] (X (p E b) v)
        else finiteRetainedMarkedReadout l cutoff (O (p E b) v))
  have hs (k : ℕ) (hk : 0 < k) : ∀ᵐ u ∂U k, HasFiniteApproximants u ∧ u.perimeter = 2*k :=
    (ae_hasFiniteApproximants (hU k hk)).and (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hk (hU k hk))
  have hZ (z : A) (b : Bool) : AEMeasurable (Z z b) σ := by
    cases z with
    | inl v => exact aemeasurable_const
    | inr E =>
      change AEMeasurable (fun v => R E b (if tagged E b then
        retainedMarkedReadout l cutoff 0 0 [] (X (p E b) v)
        else finiteRetainedMarkedReadout l cutoff (O (p E b) v))) σ
      by_cases ht : tagged E b
      · simp only [ite_eq_left ht]
        have hme : AEMeasurable (retainedMarkedReadout l cutoff 0 0 [])
            (σ.map (X (p E b))) := by
          rw [(hX _ (hpos E b)).map_eq]
          exact aemeasurable_retainedMarkedReadout (hs _ (hpos E b)) l cutoff 0 0 []
        exact (hR E b).comp_aemeasurable (hme.comp_measurable (hX _ (hpos E b)).measurable)
      · simp only [ite_eq_right ht]
        exact ((hR E b).comp ((measurable_finiteRetainedMarkedReadout l cutoff).comp
          (hO _ (hpos E b)).measurable)).aemeasurable
  let Z' (z : A) (b : Bool) := (hZ z b).mk (Z z b)
  have hZ' (z : A) (b : Bool) : Measurable (Z' z b) := (hZ z b).measurable_mk
  have hmap (z : A) (b : Bool) : σ.map (Z' z b) = σ.map (Z z b) :=
    Measure.map_congr (hZ z b).ae_eq_mk.symm
  have hY : AEMeasurable Y μ := aemeasurable_pi_iff.mpr fun b => by
    have H' := aemeasurable_retainedMarkedReadout (hs l hl) l cutoff 0 0 (a ++ [b])
    let f := H'.mk (retainedMarkedReadout l cutoff 0 0 (a ++ [b]))
    refine ⟨fun u => if H u = Sum.inl () then (0, fun _ _ _ _ => false) else f u,
      measurable_const.ite (hH (measurableSet_singleton (Sum.inl ()))) H'.measurable_mk, ?_⟩
    filter_upwards [H'.ae_eq_mk] with u hu
    simp only [Y, f, hu]
  let update (w : A × (Bool → V)) := (w.1, fun i => Z' w.1 i (w.2 i))
  refine ⟨H, update, p, tagged, R, hmass, ?_, hH, hc.mono fun _ hw => hw.1,
    measurePreserving_restart_row_of_code_rectangles hH hY Z' hZ' ?_⟩
  · refine ae_all_iff.mpr fun E => ae_all_iff.mpr fun b => ?_
    have hEval := measurePreserving_eval (fun _ : Bool => σ) b
    exact hEval.quasiMeasurePreserving.ae ((hZ (Sum.inr E) b).ae_eq_mk.symm)
  intro z C hC
  simp_rw [hmap]
  cases z with
  | inl u =>
    cases u
    have hz (b : Bool) : σ.map (Z (Sum.inl ()) b) = Measure.dirac (0, fun _ _ _ _ => false) := by
      simp [Z]
    rw [show (∏ b, (σ.map (Z (Sum.inl ()) b)) (C b)) =
        ∏ b, (Measure.dirac (0, fun _ _ _ _ => false) : Measure RetainedMarkedReadout) (C b) from
      Finset.prod_congr rfl fun b _ => by rw [hz]]
    exact measure_empty_code_rectangle (Sum.inl ()) (0, fun _ _ _ _ => false)
      (fun u hu b => by simp only [Y, ite_eq_left hu]) C hC
  | inr E =>
    have hhc : (H ⁻¹' {Sum.inr E}) =ᵐ[μ] E.val :=
      hc.mono fun u hu => propext (hu.1 E)
    have hrow : {u | H u = Sum.inr E ∧ ∀ b, Y u b ∈ C b} =ᵐ[μ]
        {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u ∈ C b} := by
      filter_upwards [hc] with u hu
      apply propext
      simp only [← hu.1 E]
      exact and_congr_right (fun he => by simp [Y, he])
    rw [measure_congr hrow, measure_congr hhc, hrect E C hC]
    apply congrArg (μ E.val * ·)
    apply Finset.prod_congr rfl
    intro b _
    change _ = (σ.map (Z (Sum.inr E) b)) (C b)
    by_cases ht : tagged E b
    · simp only [Z, Sum.elim_inr, ite_eq_left ht]
      exact (measure_map_seed_restore (hX _ (hpos E b))
        (aemeasurable_retainedMarkedReadout (hs _ (hpos E b)) l cutoff 0 0 [])
        (hR E b) (hC b)).symm
    · simp only [Z, Sum.elim_inr, ite_eq_right ht]
      exact (measure_map_seed_restore (hO _ (hpos E b))
        (measurable_finiteRetainedMarkedReadout l cutoff).aemeasurable
        (hR E b) (hC b)).symm

/-- The selected fixed-address sibling history uses a live pointed
cylinder or an absorbed cylinder. The empty code records the
absence of a common settled sibling continuation. -/
theorem exists_measurable_pointedSibling_selected_code (q : ℕ → NNReal) (l cutoff : ℕ) (a : List Bool) :
    let C := PointedSiblingCylinder l cutoff a ⊕ AbsorbedSiblingCylinder l cutoff a
    ∃ H : PMap → Unit ⊕ C, Measurable H ∧
      ∀ᵐ u ∂pointedBoltzmannLaw q l,
        (∀ E : C, H u = Sum.inr E ↔ u ∈ E.elim Subtype.val Subtype.val) ∧
        (H u ≠ Sum.inl () ↔ ∃ n k, SiblingContinuationStop cutoff a u.map n k) := by
  intro C
  let A := Unit ⊕ C
  obtain ⟨H₁, _, Hlive⟩ := exists_measurable_pointedSibling_code q l cutoff a
  obtain ⟨H₂, _, Habsorbed⟩ := exists_measurable_absorbedSibling_code q l cutoff a
  let H (u : PMap) : A := (H₂ u).elim
    (fun _ => (H₁ u).map id Sum.inl) (fun E => Sum.inr (Sum.inr E))
  have hc : ∀ᵐ u ∂pointedBoltzmannLaw q l, ∀ E : C, H u = Sum.inr E ↔ u ∈ E.elim Subtype.val Subtype.val := by
    filter_upwards [Hlive, Habsorbed] with u hu hk
    have hd : H₁ u = Sum.inl () ∨ H₂ u = Sum.inl () := by
      by_contra! h
      obtain ⟨n, j, ⟨hu₀, hmark⟩, k, hs⟩ := hu.2.mp h.1
      obtain ⟨n', k', hs', hi⟩ := hk.2.mp h.2
      let : Finite u.map.Dart := hu₀
      obtain rfl := siblingContinuationStop_time_unique hs hs'
      let d := (layerAlgorithm.explore u.map n).holes[j]'hmark.1
      have hget : (layerAlgorithm.explore u.map n).holes[j]? = some d := List.getElem?_eq_getElem hmark.1
      have Hf := frontier_of_reachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map n)
      exact ((not_internalVertexSet_iff Hf u.pt).mpr
        ⟨d, List.mem_of_getElem? hget, (hmark.2 d hget).1⟩) hi
    intro E
    cases E with
    | inl E =>
      change H u = Sum.inr (Sum.inl E) ↔ u ∈ E.val
      cases h₂ : H₂ u with
      | inl v =>
        cases v
        have hH : H u = (H₁ u).map id Sum.inl := by simp only [H, h₂, Sum.elim_inl]
        rw [hH]
        cases h₁ : H₁ u with
        | inl v => simpa [h₁, Sum.map_inl, Sum.inl_ne_inr] using hu.1 E
        | inr F =>
          change Sum.inr (Sum.inl F) = Sum.inr (Sum.inl E) ↔ u ∈ E.val
          exact ⟨fun h => (hu.1 E).mp (h₁.trans (congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h)))),
            fun h => congrArg (fun z : PointedSiblingCylinder l cutoff a => (Sum.inr (Sum.inl z) : A))
              (Sum.inr.inj (h₁.symm.trans ((hu.1 E).mpr h)))⟩
      | inr F =>
        have h₁ := hd.resolve_right (by rw [h₂]; exact Sum.inr_ne_inl)
        have hH : H u = Sum.inr (Sum.inr F) := by simp only [H, h₂, Sum.elim_inr]
        rw [hH]
        exact ⟨fun h => (Sum.inr_ne_inl (Sum.inr.inj h)).elim,
          fun h => (Sum.inl_ne_inr (h₁.symm.trans ((hu.1 E).mpr h))).elim⟩
    | inr E =>
      change H u = Sum.inr (Sum.inr E) ↔ u ∈ E.val
      cases h₂ : H₂ u with
      | inl v =>
        cases v
        have hH : H u = (H₁ u).map id Sum.inl := by simp only [H, h₂, Sum.elim_inl]
        rw [hH]
        refine ⟨fun h => ?_, fun h => (Sum.inl_ne_inr (h₂.symm.trans ((hk.1 E).mpr h))).elim⟩
        cases h₁ : H₁ u with
        | inl v =>
          rw [h₁] at h
          exact (Sum.inl_ne_inr h).elim
        | inr F =>
          rw [h₁] at h
          exact (Sum.inl_ne_inr (Sum.inr.inj h)).elim
      | inr F =>
        have hH : H u = Sum.inr (Sum.inr F) := by simp only [H, h₂, Sum.elim_inr]
        rw [hH]
        exact ⟨fun h => (hk.1 E).mp (h₂.trans (congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h)))),
          fun h => congrArg (fun z : AbsorbedSiblingCylinder l cutoff a => (Sum.inr (Sum.inr z) : A))
            (Sum.inr.inj (h₂.symm.trans ((hk.1 E).mpr h)))⟩
  refine ⟨H, fun _ _ => trivial, ?_⟩
  filter_upwards [hc, Hlive, Habsorbed, ae_pointedBoltzmann_finiteDart q l] with u hu hlive habs hfin
  let : Finite u.map.Dart := hfin
  refine ⟨hu, ?_⟩
  have hnone : H u = Sum.inl () ↔ H₁ u = Sum.inl () ∧ H₂ u = Sum.inl () := by
    cases h₁ : H₁ u <;> cases h₂ : H₂ u <;> simp [H, h₁, h₂]
  constructor
  · intro hn
    by_cases h : H₂ u = Sum.inl ()
    · obtain ⟨n, _, _, k, hk⟩ := hlive.2.mp fun h₁ => hn (hnone.mpr ⟨h₁, h⟩)
      exact ⟨n, k, hk⟩
    · obtain ⟨n, k, hk, _⟩ := habs.2.mp h
      exact ⟨n, k, hk⟩
  · rintro ⟨n, k, hk⟩ hn
    obtain ⟨h₁, h₂⟩ := hnone.mp hn
    by_cases hi : u.pt ∈ internalVertexSet (layerAlgorithm.explore u.map n)
    · exact (habs.2.mpr ⟨n, k, hk, hi⟩) h₂
    · have hfront := frontier_of_reachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map n)
      obtain ⟨d, hd, hpt⟩ := (not_internalVertexSet_iff hfront u.pt).mp hi
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
      exact (hlive.2.mpr ⟨n, j,
        ⟨hfin, (List.getElem?_eq_some_iff.mp hj).1, (pointedInHole_univ_iff layerAlgorithm hj).mpr hpt⟩,
        k, hk⟩) h₁

/-- The selected pointed code chooses live pointed restarts while the
point is in a daughter and ordinary restarts after absorption. -/
theorem exists_measurePreserving_pointedSibling_update
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) (a : List Bool)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    (X : ℕ → V → PMap) (O : ℕ → V → BMap)
    (hX : ∀ p > 0, MeasurePreserving (X p) σ (pointedBoltzmannLaw q p))
    (hO : ∀ p > 0, MeasurePreserving (O p) σ (boltzmannLaw q p)) :
    let C := PointedSiblingCylinder l cutoff a ⊕ AbsorbedSiblingCylinder l cutoff a
    let A := Unit ⊕ C
    ∃ (H : PMap → A) (update : A × (Bool → V) → A × (Bool → RetainedMarkedReadout)),
      ∃ (p : C → Bool → ℕ) (tagged : C → Bool → Prop)
        (restore : C → Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      (∀ E u, u ∈ E.elim Subtype.val Subtype.val → ∀ b, p E b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      (∀ E (w : Bool → V) b,
        (update (Sum.inr E, w)).2 b = restore E b
          (if tagged E b then finiteRetainedMarkedReadout l cutoff (X (p E b) (w b)).map
           else finiteRetainedMarkedReadout l cutoff (O (p E b) (w b)))) ∧
      Measurable H ∧
      (∀ᵐ u ∂pointedBoltzmannLaw q l, ∀ E : C, H u = Sum.inr E ↔ u ∈ E.elim Subtype.val Subtype.val) ∧
      MeasurePreserving update (((pointedBoltzmannLaw q l).map H).prod (Measure.pi (fun _ : Bool => σ)))
        ((pointedBoltzmannLaw q l).map (fun u => (H u, fun b =>
          if H u = Sum.inl () then (0, fun _ _ _ _ => false)
          else retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map))) := by
  intro C A
  obtain ⟨H, hH, hc⟩ := exists_measurable_pointedSibling_selected_code q l cutoff a
  let μ := pointedBoltzmannLaw q l
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hl (partWpt_pos hq hl) (partWpt_ne_top hq hl).lt_top
  have hc : ∀ᵐ u ∂μ, ∀ E : C, H u = Sum.inr E ↔ u ∈ E.elim Subtype.val Subtype.val :=
    hc.mono fun _ h => h.1
  choose p₁ tagged R₁ hpos₁ hR₁ hmass₁ hrect₁ using
    fun E : PointedSiblingCylinder l cutoff a => measure_pointedSibling_ambient_rectangle hq E
  choose p₂ R₂ hpos₂ hR₂ hmass₂ hrect₂ using
    fun E : AbsorbedSiblingCylinder l cutoff a => measure_absorbedSibling_ambient_rectangle hq E
  let Y (u : PMap) (b : Bool) := if H u = Sum.inl () then (0, fun _ _ _ _ => false)
    else retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map
  let Z (z : A) (b : Bool) (v : V) : RetainedMarkedReadout :=
    z.elim (fun _ => (0, fun _ _ _ _ => false)) fun E =>
      E.elim (fun E => R₁ E b
        (if tagged E b then finiteRetainedMarkedReadout l cutoff (X (p₁ E b) v).map
          else finiteRetainedMarkedReadout l cutoff (O (p₁ E b) v)))
        (fun E => R₂ E b (finiteRetainedMarkedReadout l cutoff (O (p₂ E b) v)))
  have hZ (z : A) (b : Bool) : Measurable (Z z b) := by
    rcases z with _ | (E | E)
    · exact measurable_const
    · change Measurable (fun v => R₁ E b (if tagged E b then _ else _))
      by_cases ht : tagged E b
      · simp only [ite_eq_left ht]
        exact (hR₁ E b).comp ((show Measurable (fun u : PMap => finiteRetainedMarkedReadout l cutoff u.map)
          from fun _ _ => trivial).comp (hX _ (hpos₁ E b)).measurable)
      · simp only [ite_eq_right ht]
        exact (hR₁ E b).comp ((measurable_finiteRetainedMarkedReadout l cutoff).comp
          (hO _ (hpos₁ E b)).measurable)
    · exact (hR₂ E b).comp ((measurable_finiteRetainedMarkedReadout l cutoff).comp (hO _ (hpos₂ E b)).measurable)
  have hY : Measurable Y := fun _ _ => trivial
  let update (w : A × (Bool → V)) := (w.1, fun i => Z w.1 i (w.2 i))
  let p (E : C) := E.elim p₁ p₂
  let tag (E : C) := E.elim tagged (fun _ _ => False)
  let restore (E : C) := E.elim R₁ R₂
  refine ⟨H, update, p, tag, restore, ?_, ?_, hH, hc,
    measurePreserving_restart_row_of_code_rectangles hH hY.aemeasurable Z hZ ?_⟩
  · rintro (E | E) u hu b
    · exact hmass₁ E u hu b
    · exact hmass₂ E u hu b
  · rintro (E | E) w b
    · rfl
    · simp [update, Z, restore, p, tag]
  intro z B hB
  rcases z with ⟨⟩ | E
  · have hz (b : Bool) : σ.map (Z (Sum.inl ()) b) = Measure.dirac (0, fun _ _ _ _ => false) := by
      simp [Z]
    simp_rw [hz]
    exact measure_empty_code_rectangle (Sum.inl ()) (0, fun _ _ _ _ => false)
      (fun u hu b => by simp only [Y, ite_eq_left hu]) B hB
  have hhc : (H ⁻¹' {Sum.inr E}) =ᵐ[μ] E.elim Subtype.val Subtype.val :=
    hc.mono fun u hu => propext (hu E)
  have hrow : {u | H u = Sum.inr E ∧ ∀ b, Y u b ∈ B b} =ᵐ[μ]
      {u | u ∈ E.elim Subtype.val Subtype.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ B b} := by
    filter_upwards [hc] with u hu
    apply propext
    simp only [← hu E]
    exact and_congr_right (fun he => by simp [Y, he])
  rw [measure_congr hrow, measure_congr hhc]
  cases E with
  | inl E =>
    change μ {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ B b} =
      μ E.val * _
    rw [hrect₁ E B hB]
    apply congrArg (μ E.val * ·)
    apply Finset.prod_congr rfl
    intro b _
    change _ = (σ.map (Z (Sum.inr (Sum.inl E)) b)) (B b)
    by_cases ht : tagged E b
    · simp only [Z, Sum.elim_inr, Sum.elim_inl, ite_eq_left ht]
      exact (measure_map_seed_restore (hX _ (hpos₁ E b))
        (f := fun u => finiteRetainedMarkedReadout l cutoff u.map)
        (show AEMeasurable _ _ from (show Measurable
          (fun u : PMap => finiteRetainedMarkedReadout l cutoff u.map) from fun _ _ => trivial).aemeasurable)
        (hR₁ E b) (hB b)).symm
    · simp only [Z, Sum.elim_inr, Sum.elim_inl, ite_eq_right ht]
      exact (measure_map_seed_restore (hO _ (hpos₁ E b))
        (measurable_finiteRetainedMarkedReadout l cutoff).aemeasurable (hR₁ E b) (hB b)).symm
  | inr E =>
    change μ {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ B b} =
      μ E.val * _
    rw [hrect₂ E B hB]
    apply congrArg (μ E.val * ·)
    exact Finset.prod_congr rfl fun b _ =>
      (measure_map_seed_restore (hO _ (hpos₂ E b))
        (measurable_finiteRetainedMarkedReadout l cutoff).aemeasurable (hR₂ E b) (hB b)).symm

end GrowthFragmentationMartingales.T68W
