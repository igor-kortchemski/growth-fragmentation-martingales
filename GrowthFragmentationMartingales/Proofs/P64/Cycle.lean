/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.CycleBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P64

/-- A sequence of generating-function parameters approaching one from below. -/
private theorem exists_transform_parameters :
    ∃ s : ℕ → ℝ≥0∞, (∀ k, s k < 1) ∧ Tendsto s atTop (𝓝 1) := by
  let r (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k => 1 - r k) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  refine ⟨fun k => ENNReal.ofReal (1 - r k), fun k => ?_, ?_⟩
  · rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    dsimp only [r]
    have hp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  · simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hlim

/-- Fatou gives one inequality. An integrable upper error with vanishing
coefficient gives the other, even before integrability of the limit is known. -/
private theorem lintegral_eq_of_vanishing_upper_error {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ≥0∞} {f g : α → ℝ≥0∞} {r : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hF : ∀ k, Measurable (F k)) (hf : Measurable f) (hg : Measurable g)
    (hfg : (∫⁻ x, g x ∂μ) ≠ ∞)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hr : Tendsto r atTop (𝓝 0))
    (hupper : ∀ k, ∀ᵐ x ∂μ, F k x ≤ f x + r k * g x)
    (hint : Tendsto (fun k => ∫⁻ x, F k x ∂μ) atTop (𝓝 a)) :
    ∫⁻ x, f x ∂μ = a := by
  apply le_antisymm
  · calc
      _ = ∫⁻ x, liminf (fun k => F k x) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun _ h => h.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ x, F k x ∂μ) atTop := lintegral_liminf_le hF
      _ = a := hint.liminf_eq
  · have hlim' : Tendsto (fun k => (∫⁻ x, f x ∂μ) + r k * (∫⁻ x, g x ∂μ))
        atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (ENNReal.Tendsto.mul_const hr (Or.inr hfg))
    apply le_of_tendsto_of_tendsto' hint hlim'
    intro k
    rw [← lintegral_const_mul _ hg, ← lintegral_add_left hf]
    exact lintegral_mono_ae (hupper k)

/-- The finite-law transform identities give the cycle integral identity
over one peeling step on each finite-reference exploration event. -/
theorem setLIntegral_cycleMart_succ_explore {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    (n : ℕ) (m : BMap) [Finite m.Dart] :
    let S := {u | (A.explore m n).Same (A.explore u n)}
    (∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ n u) ∂boltzmannLaw q ℓ) =
      ∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ (n + 1) u) ∂boltzmannLaw q ℓ := by
  intro S
  let μ := boltzmannLaw q ℓ
  have hS : MeasurableSet[A.filtration n] S := measurableSet_filtration_explore A m n
  have hSm := A.filtration.le _ _ hS
  obtain ⟨s, hs, hs₁⟩ := exists_transform_parameters
  let t (k : ℕ) := (leafTransform (P61.mobileOffspring q γ hq) (s k)).toReal
  let r (k : ℕ) := ENNReal.ofReal ((1 - (s k).toReal) / (1 - t k))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, t, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (leafTransform_ratio_tendsto_zero hq hs hs₁)
  let F (k : ℕ) := normalizedDeficit hq A (n + 1) (s k)
  let f (u : BMap) := ENNReal.ofReal (A.cycleMart q γ (n + 1) u / 2)
  let a := ENNReal.ofReal (A.cycleMart q γ n m / 2) * μ S
  have hF (k : ℕ) : Measurable (F k) :=
    (measurable_normalizedDeficit hq A (n + 1) (s k)).mono (A.filtration.le _) le_rfl
  have hf : Measurable f := by
    have hc : Measurable (A.cycleMart q γ (n + 1)) :=
      (stronglyAdapted_cycleMart A q γ (n + 1)).measurable.mono (A.filtration.le _) le_rfl
    exact (hc.div_const (2 : ℝ)).ennreal_ofReal
  have hpoint : ∀ᵐ u ∂μ.restrict S, Tendsto (fun k => F k u) atTop (𝓝 (f u)) := by
    filter_upwards [ae_restrict_of_ae (ae_finiteDart_boltzmannLaw q ℓ)] with u hfin
    let : Finite u.Dart := hfin
    exact tendsto_normalizedDeficit hq A (n + 1) hs hs₁ u
  have hleft (k : ℕ) :
      ∫⁻ u in S, normalizedDeficit hq A n (s k) u ∂μ =
        normalizedDeficit hq A n (s k) m * μ S := by
    rw [← setLIntegral_const]
    apply setLIntegral_congr_fun hSm
    intro u hu
    change (A.explore m n).Same (A.explore u n) at hu
    unfold normalizedDeficit
    rw [areaMart_eq_of_same A q γ hu, markedVolumePred_eq_of_same hq A (s k) hu]
  have hmass : Tendsto (fun k => ∫⁻ u in S, F k u ∂μ) atTop (𝓝 a) := by
    have hcon (k : ℕ) : (∫⁻ u in S, F k u ∂μ) = normalizedDeficit hq A n (s k) m * μ S :=
      (setLIntegral_normalizedDeficit_eq hq hℓ A (Nat.le_succ n) (hs k) hS).symm.trans (hleft k)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_boltzmannLaw hq hℓ
    exact (ENNReal.Tendsto.mul_const (tendsto_normalizedDeficit hq A n hs hs₁ m)
      (Or.inr (measure_ne_top μ S))).congr fun k => (hcon k).symm
  obtain ⟨C, hC, hbound⟩ := cycleErrorBound_succ_le_on_explore hq A n m
  let g (u : BMap) := ENNReal.ofReal (C * A.areaMart q γ (n + 1) u)
  have hg : Measurable g :=
    (((stronglyAdapted_areaMart A q γ (n + 1)).measurable.mono
      (A.filtration.le _) le_rfl).const_mul C).ennreal_ofReal
  have hgi : (∫⁻ u in S, g u ∂μ) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => mul_nonneg hC
      (areaMart_nonneg A hq (n + 1) u))).mp
      ((integrable_areaMart hq hℓ A (n + 1)).const_mul C).integrableOn.2).ne
  have hupper (k : ℕ) : ∀ᵐ u ∂μ.restrict S, F k u ≤ f u + r k * g u := by
    filter_upwards [ae_restrict_of_ae (ae_finiteDart_boltzmannLaw q ℓ),
      self_mem_ae_restrict hSm] with u hu hmem
    let : Finite u.Dart := hu
    have htr : t k < 1 := by
      have ht := leafTransform_lt_one hq (hs k)
      simpa only [t, ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal (ht.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr ht
    have hsr : (s k).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hs k).le
    have hratio : 0 ≤ (1 - (s k).toReal) / (1 - t k) :=
      div_nonneg (sub_nonneg.mpr hsr) (sub_nonneg.mpr htr.le)
    have hcycle : 0 ≤ A.cycleMart q γ (n + 1) u / 2 :=
      div_nonneg (cycleMart_nonneg A hq (n + 1) u) (by norm_num)
    have harea := mul_nonneg hC (areaMart_nonneg A hq (n + 1) u)
    have hle := (normalizedDeficit_toReal_le hq A (n + 1) (hs k) u).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbound u hmem) hratio))
    change normalizedDeficit hq A (n + 1) (s k) u ≤ _
    rw [← ENNReal.ofReal_toReal (normalizedDeficit_ne_top hq A (n + 1) (hs k) u)]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
      rw [ENNReal.ofReal_add hcycle (mul_nonneg hratio harea), ENNReal.ofReal_mul hratio])
  have hright : (∫⁻ u in S, f u ∂μ) = a :=
    lintegral_eq_of_vanishing_upper_error hF hf hg hgi hpoint hr hupper hmass
  have hhalf : (∫⁻ u in S, ENNReal.ofReal (A.cycleMart q γ n u / 2) ∂μ) =
      ∫⁻ u in S, f u ∂μ := by
    rw [hright]
    change _ = ENNReal.ofReal (A.cycleMart q γ n m / 2) * μ S
    rw [← setLIntegral_const]
    exact setLIntegral_congr_fun hSm fun u hu => by
      change (A.explore m n).Same (A.explore u n) at hu
      rw [cycleMart_eq_of_same A q γ hu]
  have hscale (j : ℕ) (u : BMap) :
      ENNReal.ofReal (A.cycleMart q γ j u) = (2 : ℝ≥0∞) * ENNReal.ofReal (A.cycleMart q γ j u / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp), hhalf]

/-- The nonnegative cycle process of Proposition 6.4 is a martingale
under the finite Boltzmann law, for every peeling algorithm. -/
theorem martingale_cycleMart {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) :
    Martingale (A.cycleMart q γ) A.filtration (boltzmannLaw q ℓ) :=
  martingale_cycleMart_of_explore_integrals hq hℓ A fun n m _ _ =>
    setLIntegral_cycleMart_succ_explore hq hℓ A n m

end GrowthFragmentationMartingales.P64
