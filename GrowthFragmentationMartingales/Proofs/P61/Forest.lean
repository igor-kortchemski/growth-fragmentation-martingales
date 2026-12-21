/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.StableScale
public import BGW.StableTrees.LeafConditioning.GeneralAInf.Forest
public import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
public import BGW.StableTrees.LeafConditioning.LeafMass.YLaw
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.StableTrees.ExcursionLifetime
public import BGW.LocallyFinite.Normalization
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.LocalLattice
public import BGW.StableTrees.LeafConditioning.Conditioning.AbsCont

@[expose] public section

open MeasureTheory Filter Asymptotics Function
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
open BGW.StableTrees.LeafConditioning.GeneralAInf
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
open BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P61

/-- The probability of a given total leaf count in an ordered forest. -/
noncomputable def forestLeafMass (μ : PMF ℕ) (ℓ j : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin ℓ => BGW.LocallyFinite.bienaymeLaw μ.toMeasure)
    {F | ∑ i, zetaA {0} (F i) = (j : ℕ∞)}

/-- The mobile offspring law becomes extinct almost surely, so a finite forest
has a finite total leaf count with probability one. -/
theorem forestLeafMass_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (ℓ : ℕ) :
    ∑' j : ℕ, forestLeafMass (mobileOffspring q γ hq) ℓ j = 1 := by
  classical
  let μ := mobileOffspring q γ hq
  let law := Measure.pi fun _ : Fin ℓ => BGW.LocallyFinite.bienaymeLaw μ.toMeasure
  let Good : Set (Fin ℓ → BGW.LocallyFinite.Tree) := {F | ∀ i, BGW.LocallyFinite.FiniteVertices (F i)}
  let E (j : ℕ) : Set (Fin ℓ → BGW.LocallyFinite.Tree) := {F | ∑ i, zetaA {0} (F i) = (j : ℕ∞)}
  have hmean : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) = 1 := by
    rw [lintegral_countable']
    have hcrit : IsCritical μ := mobileOffspring_critical hq
    unfold IsCritical at hcrit
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hcrit
  have hne : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using
      mobileOffspring_one_ne_one hq
  have hfinite := BGW.LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hmean.le hne
  have hae : ∀ᵐ F ∂law, F ∈ Good :=
    ae_all_iff.2 fun _ => Measure.tendsto_eval_ae_ae.eventually hfinite
  have hg (F : Fin ℓ → BGW.LocallyFinite.Tree) (hF : F ∈ Good) :
      ∃ (ts : Fin ℓ → BGW.PlaneTree), (fun i => (ts i).toLocallyFinite) = F := by
    choose ts hts using fun i => (BGW.LocallyFinite.exists_toLocallyFinite_iff (F i)).2 (hF i)
    exact ⟨ts, funext hts⟩
  have hcount : Good.Countable :=
    (Set.countable_range (fun ts : Fin ℓ → BGW.PlaneTree => fun i => (ts i).toLocallyFinite)).mono hg
  have hmeas (j : ℕ) : MeasurableSet (E j ∩ Good) :=
    (hcount.mono Set.inter_subset_right).measurableSet
  have hdis : Pairwise (Disjoint on fun j => E j ∩ Good) := by
    intro j k hne
    refine Set.disjoint_left.mpr fun F hF hF' => hne ?_
    have hj : ∑ i, zetaA {0} (F i) = (j : ℕ∞) := hF.1
    have hk : ∑ i, zetaA {0} (F i) = (k : ℕ∞) := hF'.1
    exact ENat.natCast_inj.mp (hj.symm.trans hk)
  have heq : (⋃ j, E j ∩ Good) = Good := by
    ext F
    constructor
    · intro hF
      exact (Set.mem_iUnion.mp hF).choose_spec.2
    · intro hF
      obtain ⟨ts, rfl⟩ := hg F hF
      refine Set.mem_iUnion.mpr ⟨∑ i, GeneralA.Marked.treeACount {0} (ts i), ?_, hF⟩
      change ∑ i, zetaA {0} ((ts i).toLocallyFinite) = _
      simp only [GeneralA.MarkedLaw.zetaA_toLocallyFinite, Nat.cast_sum]
  have hmeasure (j : ℕ) : law (E j) = law (E j ∩ Good) := by
    apply measure_congr
    filter_upwards [hae] with F hF
    exact propext (iff_self_and.mpr (fun _ => hF))
  change ∑' j, law (E j) = 1
  simp_rw [hmeasure]
  rw [← measure_iUnion hdis hmeas, heq]
  exact (measure_congr (ae_eq_univ.mpr hae)).trans measure_univ

/-- The probability of a leaf count is the sum of the finite forest weights, grouped
by the total number of vertices. -/
theorem forestLeafMass_eq_tsum_size {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ j : ℕ) :
    let μ := mobileOffspring q γ hq
    forestLeafMass μ ℓ j = ∑' m : ℕ, forestLeafWeight μ ℓ m j := by
  classical
  intro μ
  have hc := mobileOffspring_critical hq
  have hne := mobileOffspring_one_ne_one hq
  have h : forestLeafMass μ ℓ j = psi μ j ℓ :=
    (LeafLimitsGeneral.LocalLattice.psi_eq_markedForest hc hne j ℓ).symm
  rw [h, psi_eq_forestLeafSetWeight, forestLeafSetWeight]
  simp only [forestLeafWeight, Set.mem_singleton_iff]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro t
  rw [tsum_eq_single (BGW.PlaneForest.size t)]
  · by_cases ht : t.length = ℓ ∧ forestLeafCount t = j
    · simp [ht.1, ht.2, ← weight_toMeasure, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    · simp [ht]
  · intro m hm
    simp [Ne.symm hm]

/-- Marked Kemperman's formula for the forest with the mobile offspring law. -/
theorem forestLeafMass_eq_blockWalk {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ j : ℕ} (hℓ : 0 < ℓ) (hj : 0 < j) :
    let μ := mobileOffspring q γ hq
    forestLeafMass μ ℓ j = (ℓ : ℝ≥0∞) * (j : ℝ≥0∞)⁻¹ *
      intWalk (blockStep μ {0}) j {-(ℓ : ℤ)} :=
  Forest.zetaA_forest_blockLaw (mobileOffspring_critical hq)
    (mobileOffspring_one_ne_one hq) {0} hℓ hj

/-- The fixed-perimeter leaf-count local limit, on the pinned library's norming scale. -/
theorem forestLeafMass_localLimit {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    let μ := mobileOffspring q γ hq
    let a := θ + 1 / 2
    let b := fun j : ℕ => norming (BGW.StableTrees.stepLaw μ) a ⌊(j : ℝ) / (μ 0).toReal⌋₊
    Tendsto (fun j : ℕ => (j : ℝ) * b j * (forestLeafMass μ ℓ j).toReal)
      atTop (𝓝 ((ℓ : ℝ) * Scalar.stableDensity a 0)) := by
  intro μ a b
  have hDA := mobileOffspring_stableDomain hq
  let ν := blockStep μ {0}
  have hc : IsCritical μ := mobileOffspring_critical hq
  have hne : μ 1 ≠ 1 := mobileOffspring_one_ne_one hq
  have hzero : μ.toMeasure ({0} : Set ℕ) = μ 0 :=
    μ.toMeasure_apply_singleton 0 (measurableSet_singleton 0)
  have hA : μ.toMeasure ({0} : Set ℕ) ≠ 0 := hzero.trans_ne (mobileOffspring_zero_pos hq).ne'
  obtain ⟨hprob, hi, hm⟩ := BlockStable.blockStep_firstMoment hc hA
  have : IsProbabilityMeasure ν := hprob
  change mean ν = 0 at hm
  have hb : Monotone b := by
    simpa only [b, ← hzero] using BlockStable.monotone_norming_floor hc hne hDA hA
  have hattr : IsStableAttracted ν a (mean ν) b := by
    rw [hm]
    simpa only [b, ← hzero] using BlockStable.blockStep_isStableAttracted hc hne hDA hA
  obtain ⟨hspan, hsupp⟩ := blockLaw_span hc hne hA
  rw [mobileOffspring_leafSpan hq] at hspan hsupp
  have he : Tendsto (fun j : ℕ => b j * intWalkProb ν j (-(ℓ : ℤ)) -
      Scalar.stableDensity a (-(ℓ : ℝ) / b j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract ν hi hspan (-1) hsupp hb hattr
      (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hh := hN j hj (-(ℓ : ℤ))
    simp only [Nat.cast_one, one_dvd, ite_true, one_mul, hm, mul_zero, sub_zero,
      Int.cast_neg, Int.cast_natCast] at hh
    rw [Real.dist_eq, sub_zero]
    exact hh.trans_lt (half_lt_self hε)
  have hB := TransformConvergence.tendsto_atTop ν hattr
  have harg : Tendsto (fun j => -(ℓ : ℝ) / b j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB
  have hden := (Scalar.continuous_stableDensity hattr.alpha_mem).continuousAt.tendsto.comp harg
  have hlim := (he.add hden).const_mul (ℓ : ℝ)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  rw [forestLeafMass_eq_blockWalk hq hℓ hj, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change (ℓ : ℝ) * (b j * intWalkProb ν j (-(ℓ : ℤ)) -
      Scalar.stableDensity a (-(ℓ : ℝ) / b j) +
      Scalar.stableDensity a (-(ℓ : ℝ) / b j)) =
    (j : ℝ) * b j * ((ℓ : ℝ) * (j : ℝ)⁻¹ * intWalkProb ν j (-(ℓ : ℤ)))
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp
  ring

/-- The scale of the forest leaf count, including the factor from sampling the offspring
walk at its leaf times. -/
theorem forestLeafNorming_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    let μ := mobileOffspring q γ hq
    let a := θ + 1 / 2
    let A := c * Real.Gamma (-a) / (2 * γ * √Real.pi)
    (fun j : ℕ => norming (BGW.StableTrees.stepLaw μ) a ⌊(j : ℝ) / (μ 0).toReal⌋₊) ~[atTop]
      fun j => A ^ (1 / a) * (j : ℝ) ^ (1 / a) := by
  intro μ a A
  let D := 2 * c / √Real.pi * Real.Gamma (-a)
  have hc := hq.2.1
  have hγ := hq.2.2.1
  have pa : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have qa : a < 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have hG : 0 < Real.Gamma (-a) := by
    have hg := negGamma_eq pa qa
    exact pos_of_mul_pos_right (hg.1 ▸ hg.2.2) (by linarith)
  have hD : 0 < D := by dsimp [D]; positivity
  have hzero : (μ 0).toReal = 4 * γ := ENNReal.toReal_ofReal (by positivity)
  have hp : 0 < (μ 0).toReal := by rw [hzero]; positivity
  have hj := tendsto_natCast_atTop_atTop.atTop_div_const hp
  have htop : Tendsto (fun j : ℕ => ⌊(j : ℝ) / (μ 0).toReal⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hj
  have hfloor := Asymptotics.isEquivalent_nat_floor.comp_tendsto hj
  have h := (mobileOffspring_norming hq).comp_tendsto htop
  refine h.trans (((IsEquivalent.refl (u := fun _ : ℕ => D ^ (1 / a))).mul
    (hfloor.rpow (r := 1 / a) (show 0 ≤ (fun j : ℕ => (j : ℝ) / (μ 0).toReal) by
      intro j; positivity))).trans (EventuallyEq.isEquivalent ?_))
  filter_upwards with j
  change D ^ (1 / a) * ((j : ℝ) / (μ 0).toReal) ^ (1 / a) = A ^ (1 / a) * (j : ℝ) ^ (1 / a)
  have hDA : D / (μ 0).toReal = A := by
    rw [hzero]
    dsimp [D, A]
    field_simp
    ring
  rw [Real.div_rpow (Nat.cast_nonneg j) hp.le, ← hDA, Real.div_rpow hD.le hp.le]
  ring

/-- Fixed-perimeter forest leaf counts with the explicit scale and Gamma coefficient. -/
theorem forestLeafMass_equivalent {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    let a := θ + 1 / 2
    let A := c * Real.Gamma (-a) / (2 * γ * √Real.pi)
    (fun j : ℕ => (forestLeafMass (mobileOffspring q γ hq) ℓ j).toReal) ~[atTop]
      fun j => (ℓ : ℝ) * A ^ (-(1 / a)) / |Real.Gamma (-(1 / a))| *
        (j : ℝ) ^ (-(1 + 1 / a)) := by
  intro a A
  let μ := mobileOffspring q γ hq
  let b := fun j : ℕ => norming (BGW.StableTrees.stepLaw μ) a ⌊(j : ℝ) / (μ 0).toReal⌋₊
  let L := (ℓ : ℝ) * Scalar.stableDensity a 0
  have ha₁ : 1 < a := by have := hq.2.2.2.1; dsimp [a]; linarith
  have ha₂ : a < 2 := by have := hq.2.2.2.2.1; dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have ha' : 1 / a < 1 := (div_lt_one ha).mpr ha₁
  have hG : 0 < Real.Gamma (-a) := by
    have hg := negGamma_eq ha₁ ha₂
    exact pos_of_mul_pos_right (hg.1 ▸ hg.2.2) ha.le
  have hc := hq.2.1
  have hγ := hq.2.2.1
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < L := mul_pos (by exact_mod_cast hℓ) (Scalar.stableDensity_zero_pos ⟨ha₁, ha₂.le⟩)
  have hΓ := Real.Gamma_add_one (s := -(1 / a)) (neg_ne_zero.mpr (one_div_ne_zero ha.ne'))
  have hΓpos : 0 < Real.Gamma (1 - 1 / a) := Real.Gamma_pos_of_pos (by linarith)
  have hΓeq : Real.Gamma (1 - 1 / a) = -(1 / a) * Real.Gamma (-(1 / a)) := by
    rwa [show 1 - 1 / a = -(1 / a) + 1 by ring]
  have hΓneg : Real.Gamma (-(1 / a)) < 0 := by
    have hp : 0 < (-(1 / a)) * Real.Gamma (-(1 / a)) := hΓeq ▸ hΓpos
    exact neg_of_mul_pos_right hp (neg_nonpos.mpr (one_div_nonneg.mpr ha.le))
  have hD : Scalar.stableDensity a 0 = 1 / |Real.Gamma (-(1 / a))| := by
    rw [stableDensity_zero_eq_inv_theta_gamma ⟨ha₁, ha₂.le⟩, hΓeq, abs_of_neg hΓneg]
    field_simp
  have ht := (isEquivalent_const_iff_tendsto hL.ne').mpr (forestLeafMass_localLimit hq hℓ)
  have hb : (fun j : ℕ => b j) ~[atTop] fun j => A ^ (1 / a) * (j : ℝ) ^ (1 / a) :=
    forestLeafNorming_equivalent hq
  have hbp := hb.eventually_pos (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    positivity)
  have hjb := (IsEquivalent.refl (u := fun j : ℕ => (j : ℝ))).mul hb
  refine (EventuallyEq.isEquivalent ?_).trans ((ht.div hjb).trans (EventuallyEq.isEquivalent ?_))
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hbp] with j hj hbj
    have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    change _ = (j : ℝ) * b j * (forestLeafMass μ ℓ j).toReal / ((j : ℝ) * b j)
    field_simp
    rfl
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    change L / ((j : ℝ) * (A ^ (1 / a) * (j : ℝ) ^ (1 / a))) =
      (ℓ : ℝ) * A ^ (-(1 / a)) / |Real.Gamma (-(1 / a))| * (j : ℝ) ^ (-(1 + 1 / a))
    rw [Real.rpow_neg hA.le, Real.rpow_neg hj'.le, Real.rpow_add hj', Real.rpow_one]
    dsimp [L]
    rw [hD]
    ring

end GrowthFragmentationMartingales.P61
