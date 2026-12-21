/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.LiveHistoryRestart
public import Mathlib.MeasureTheory.Constructions.Cylinders

public section

open MeasureTheory Set BigOperators
open scoped ENNReal NNReal
open BGW.StableTrees BGW.Skorokhod PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.P52

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → Path} {θ ρ C α : ℝ}
  {c : Characteristics} {ξ : Ω' → Path} {ζ : Ω' → ℝ≥0∞}

theorem stableAlive_size_pos (hX : IsStableProcess θ ρ C X μ) {x : ℝ} {t : ℝ≥0}
    {ω : Ω} (hω : ω ∈ stableAlive hX x t) : 0 < x + X ω t := by
  have hp := runningInfLoc_le_eval (stableCadlagPath hX ω) t ⟨t, le_rfl⟩
  have hpos : 0 < x + runningInfLoc (stableCadlagPath hX ω) t := hω
  change runningInfLoc (stableCadlagPath hX ω) t ≤ X ω t at hp
  linarith

private theorem lintegral_live_product_eq (hX : IsStableProcess θ ρ C X μ)
    (hξ : IsDriver c ξ ζ ν)
    (hrows : ∀ t y, 0 < y → stableWeightedLaw hX 0 t y = N14.liveLaw α ν ξ ζ t y)
    {x : ℝ} (hx : 0 < x) (S : Finset ℝ≥0) (g : ℝ≥0 → ℝ → ℝ≥0∞)
    (hg : ∀ r ∈ S, Measurable (g r)) (t : ℝ≥0) (ht : ∀ r ∈ S, r ≤ t)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω)
    (∫⁻ ω in stableAlive hX x t, (∏ r ∈ S, g r (x + X ω r)) * f (x + X ω t) ∂μ) =
      ∫⁻ ω in {v | 0 < Y v t}, (∏ r ∈ S, g r (Y ω r)) * f (Y ω t) ∂ν := by
  classical
  let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω)
  induction S using Finset.induction_on_max generalizing t f with
  | empty =>
      simp only [Finset.prod_empty, one_mul]
      rw [← lintegral_stableKilledLaw hX t x hf, ← lintegral_liveLaw_restrict hξ α x t hf, hrows t x hx]
  | insert a S ha ih =>
      have haS : a ∉ S := fun haS => (lt_irrefl a) (ha _ haS)
      have hat := ht a (Finset.mem_insert_self _ _)
      let u := t - a
      have hsum : a + u = t := add_tsub_cancel_of_le hat
      let F (z : ℝ) := g a z * ∫⁻ y, f y ∂stableWeightedLaw hX 0 u z
      have hF : Measurable F := (hg _ (Finset.mem_insert_self _ _)).mul
        ((Measure.measurable_lintegral hf).comp
          ((measurable_stableWeightedLaw hX 0).comp (measurable_prodMk_left (x := u))))
      let r (i : ℝ≥0) : Iic a := ⟨min i a, min_le_right _ _⟩
      let G (p : Iic a → ℝ) := (∏ i ∈ S, g i (p (r i))) * g a (p ⟨a, le_rfl⟩)
      have hG : Measurable G :=
        (S.measurable_prod fun i hi => (hg i (Finset.mem_insert_of_mem hi)).comp
          (measurable_pi_apply (r i))).mul
          ((hg _ (Finset.mem_insert_self _ _)).comp (measurable_pi_apply (⟨a, le_rfl⟩ : Iic a)))
      have hprod (p : Path) : G (fun i : Iic a => p i) = ∏ i ∈ insert a S, g i (p i) := by
        rw [Finset.prod_insert haS, mul_comm]
        apply congrArg (fun z => z * g a (p a))
        apply Finset.prod_congr rfl
        intro i hi
        change g i (p (min i a)) = g i (p i)
        rw [min_eq_left (ha i hi).le]
      have hstable := lintegral_stableKilled_restart_past hX x a u hG hf
      have hcell := lintegral_cell_restart_past hξ (α := α) hx a u hG hf
      have hprodS (ω : Ω) : G (fun i : Iic a => x + X ω i) =
          ∏ i ∈ insert a S, g i (x + X ω i) := hprod (fun i => x + X ω i)
      simp only [hsum, hprodS] at hstable
      simp only [hsum, hprod] at hcell
      dsimp only
      rw [hstable, hcell]
      simp only [Finset.prod_insert haS]
      calc
        _ = ∫⁻ ω in stableAlive hX x a, (∏ i ∈ S, g i (x + X ω i)) * F (x + X ω a) ∂μ := by
          apply lintegral_congr
          intro ω
          dsimp only [F]
          ac_rfl
        _ = ∫⁻ ω in {v | 0 < Y v a}, (∏ i ∈ S, g i (Y ω i)) * F (Y ω a) ∂ν :=
          ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) a (fun i hi => (ha i hi).le) hF
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_lt measurable_const
            (N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hξ)
              hξ.measurable_lifetime measurable_const α : Measurable fun ω => Y ω a))] with ω hw
          have hp : 0 < Y ω a := hw
          dsimp only [F]
          rw [hrows u _ hp]
          ac_rfl

private theorem product_indicator_pi {ι : Type*} (S : Finset ι) (B : ι → Set ℝ)
    (p : ι → ℝ) :
    ∏ i ∈ S, (B i).indicator (1 : ℝ → ℝ≥0∞) (p i) =
      ((S : Set ι).pi B).indicator (1 : (ι → ℝ) → ℝ≥0∞) p := by
  classical
  by_cases hp : p ∈ (S : Set ι).pi B
  · rw [indicator_of_mem hp, Pi.one_apply]
    apply Finset.prod_eq_one
    intro i hi
    rw [indicator_of_mem (hp i hi), Pi.one_apply]
  · rw [indicator_of_notMem hp]
    have hn : ∃ i ∈ S, p i ∉ B i := by
      by_contra! h
      exact hp (fun i hi => h i hi)
    obtain ⟨i, hi, hBi⟩ := hn
    exact Finset.prod_eq_zero hi (indicator_of_notMem hBi _)

/-- Equality of the unweighted live transition rows determines the whole live history
for the stable and Lamperti processes. -/
theorem map_stableKilledPast_eq_cellPast (hX : IsStableProcess θ ρ C X μ)
    (hξ : IsDriver c ξ ζ ν)
    (hrows : ∀ t y, 0 < y → stableWeightedLaw hX 0 t y = N14.liveLaw α ν ξ ζ t y)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω)
    (μ.restrict (stableAlive hX x t)).map (fun ω (r : Iic t) => x + X ω r) =
      (ν.restrict {v | 0 < Y v t}).map (fun ω (r : Iic t) => Y ω r) := by
  classical
  let Y (ω : Ω') := cellProcess α x (ξ ω) (ζ ω)
  let A := stableAlive hX x t
  let A' := {v | 0 < Y v t}
  let P (ω : Ω) (r : Iic t) := x + X ω r
  let Q (ω : Ω') (r : Iic t) := Y ω r
  have hmP : Measurable P := measurable_pi_iff.mpr fun r => (hX.measurable r).const_add x
  have hmQ : Measurable Q := measurable_pi_iff.mpr fun _ =>
    N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hξ)
      hξ.measurable_lifetime measurable_const α
  let := hX.isProbabilityMeasure
  let := hξ.isProbabilityMeasure
  change (μ.restrict A).map P = (ν.restrict A').map Q
  apply ext_of_generate_finite (squareCylinders fun _ : Iic t => {B : Set ℝ | MeasurableSet B})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => by simp))
  · rintro B ⟨S, b, hb, rfl⟩
    have hm (r : Iic t) : MeasurableSet (b r) := hb r (mem_univ _)
    have hB := MeasurableSet.pi S.countable_toSet (fun r _ => hm r)
    let g (r : ℝ≥0) : ℝ → ℝ≥0∞ :=
      if hr : r ∈ Iic t then (b ⟨r, hr⟩).indicator 1 else 1
    have hg (r : ℝ≥0) : Measurable (g r) := by
      dsimp only [g]
      split
      · exact measurable_const.indicator (hm _)
      · exact measurable_const
    have hgprod (p : Path) :
        (∏ r ∈ S.map (Function.Embedding.subtype (· ∈ Iic t)), g r (p r)) =
          ((S : Set (Iic t)).pi b).indicator (1 : (Iic t → ℝ) → ℝ≥0∞) (fun r => p r) := by
      rw [Finset.prod_map, ← product_indicator_pi]
      apply Finset.prod_congr rfl
      intro r _
      dsimp only [g, Function.Embedding.subtype_apply]
      rw [dite_eq_left r.2]
    have h := lintegral_live_product_eq hX hξ hrows hx (S.map (Function.Embedding.subtype _)) g
      (fun r _ => hg r) t (by rintro _ hr; obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hr; exact r.2)
      (f := 1) measurable_const
    simp only [hgprod, Pi.one_apply, mul_one] at h
    have htest : Measurable (((S : Set (Iic t)).pi b).indicator (1 : (Iic t → ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator hB
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB,
      lintegral_map htest hmP, lintegral_map htest hmQ]
    exact h
  · rw [Measure.map_apply hmP MeasurableSet.univ, Measure.map_apply hmQ MeasurableSet.univ,
      preimage_univ, preimage_univ]
    simpa only [Finset.prod_empty, one_mul, Pi.one_apply, lintegral_one] using
      (lintegral_live_product_eq hX hξ hrows hx ∅ (fun _ => 1) (by simp) t
        (by simp) (f := 1) measurable_const)

/-- On survival at the observation time the killed and unkilled cell histories coincide. -/
theorem map_cellPast_eq_unkilled_on_live (hξ : IsDriver c ξ ζ ν) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let V := ν.restrict {w | 0 < cellProcess α x (ξ w) (ζ w) t}
    V.map (fun ω (r : Iic t) => cellProcess α x (ξ ω) (ζ ω) r) =
      V.map (fun ω (r : Iic t) => cellProcess α x (ξ ω) ⊤ r) := by
  let A := {w | 0 < cellProcess α x (ξ w) (ζ w) t}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (N6.measurable_cellProcess_eval
    measurable_const (N4.measurable_driverPath hξ) hξ.measurable_lifetime measurable_const α)
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ := ν) hm] with ω hω
  funext r
  have hk : ((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ ω) (ζ ω) :=
    (N5.cellProcess_pos_iff (hξ.cadlag ω) hx t).mp hω
  have hp : ((N5.clockScale α x * (r : ℝ≥0) : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal α (ξ ω) (ζ ω) :=
    (ENNReal.coe_le_coe.mpr (by gcongr; exact r.2)).trans_lt hk
  have hp' : ((N5.clockScale α x * (r : ℝ≥0) : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal α (ξ ω) ⊤ := by
    rw [← N6.clockCut_lt_killing_iff (hξ.cadlag ω)] at hp ⊢
    exact hp.trans_le le_top
  rw [N5.cellProcess_eq_inverse (hξ.cadlag ω) hx, ite_eq_left hp,
    N5.cellProcess_eq_inverse (hξ.cadlag ω) hx, ite_eq_left hp']

end GrowthFragmentationMartingales.P52
