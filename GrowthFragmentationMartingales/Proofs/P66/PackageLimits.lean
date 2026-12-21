/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.ChainSetting
public import GrowthFragmentationMartingales.Proofs.P66.ChainBridge
public import GrowthFragmentationMartingales.Proofs.P66.AbsorbedChain
public import GrowthFragmentationMartingales.Proofs.P66.LimitReindex
public import SelfSimilarMarkovChains.Convergence.Diagonal
public import SelfSimilarMarkovChains.Proofs.Theorem1
public import SelfSimilarMarkovChains.Proofs.Theorem2
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitLaw

public section

open Filter MeasureTheory SelfSimilarMarkovChains Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Apply the transient or absorbing invariance principle once the three
perimeter kernels have been identified with the corresponding map processes.
For an absorbed process the second premise identifies its stopped version. -/
theorem tendstoInLaw_of_perimeterSetting {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ℕ+ → Measure Ω} {X : ℕ+ → ℕ → Ω → ℕ+}
    {ν : Measure W} {ξ : ℝ≥0 → W → ℝ}
    (hset : Setting (perimeterKernel hq rule) (shiftedScale θ) (perimeterJumpMeasure rule c θ)
      (perimeterDrift rule c θ) 0 θ μ X ν ξ)
    (hup : rule = .infinite → ¬ DriftsToBot ξ ν)
    (hdown : rule ≠ .infinite → DriftsToBot ξ ν ∧ ∀ n, stoppedChain (X n) 1 = X n) :
    PlanarMapsGrowthFragmentations.TendstoInLaw atTop μ
      (fun n => rescaled (shiftedScale θ) n (X n)) ν
      (fun w => lamperti θ (fun t => ξ t w)) := by
  apply PlanarMapsGrowthFragmentations.D61.tendstoInLaw_iff.mpr
  by_cases hr : rule = .infinite
  · exact Theorem1.theorem1_proof hset (hup hr)
  · obtain ⟨hd, hs⟩ := hdown hr
    have hh := Theorem2.theorem2_proof hset (a3_perimeterKernel hq rule) hd 1
      (accessible_perimeterKernel hq hr)
    simpa only [hs] using hh

/-- The two package theorems apply directly to genuine perimeter chains.
The absorbed chains agree almost surely with the stopped versions in Theorem 2. -/
theorem tendstoInLaw_perimeterSetting_of_direction
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ℕ+ → Measure Ω} {X : ℕ+ → ℕ → Ω → ℕ+}
    {ν : Measure W} {ξ : ℝ≥0 → W → ℝ}
    (hset : Setting (perimeterKernel hq rule) (shiftedScale θ) (perimeterJumpMeasure rule c θ)
      (perimeterDrift rule c θ) 0 θ μ X ν ξ)
    (hup : rule = .infinite → ¬ DriftsToBot ξ ν)
    (hdown : rule ≠ .infinite → DriftsToBot ξ ν) :
    TendstoInLaw atTop μ
      (fun n => rescaled (shiftedScale θ) n (X n)) ν
      (fun w => lamperti θ (fun t => ξ t w)) := by
  by_cases hr : rule = .infinite
  · exact Theorem1.theorem1_proof hset (hup hr)
  · have hh := Theorem2.theorem2_proof hset (a3_perimeterKernel hq rule) (hdown hr) 1
      (accessible_perimeterKernel hq hr)
    refine (tendstoInLawJoint_congr_ae (fun n => ?_) (fun _ => EventuallyEq.rfl)
      EventuallyEq.rfl EventuallyEq.rfl).mp hh
    filter_upwards [ae_stoppedChain_perimeterKernel_eq hq rule (hset.chain n)] with w hw
    funext t
    unfold rescaled
    rw [hw]

/-- A scaling limit for positive initial half-perimeters implies the
limit over all natural indices when the paths at zero are constant. -/
theorem tendstoInLaw_of_succ_perimeter {Ω : Type*} {W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ℕ → Measure Ω} {Y : ℕ → Ω → ℝ≥0 → ℝ} {ν : Measure W} {Z : W → ℝ≥0 → ℝ}
    (hz : ∀ w t, Y 0 w t = 0)
    (h : TendstoInLaw atTop (fun m => μ (m + 1)) (fun m => Y (m + 1)) ν Z) :
    TendstoInLaw atTop μ Y ν Z := by
  refine ⟨?_, h.2.1, ?_, h.2.2.2.1, ?_⟩
  · intro m
    refine ⟨?_, aemeasurable_const⟩
    intro t
    cases m with
    | zero => simpa only [hz] using (aemeasurable_const (b := (0 : ℝ)) :
        AEMeasurable (fun _ : Ω => (0 : ℝ)) (μ 0))
    | succ m => exact (h.1 m).1 t
  · intro m
    cases m with
    | zero => simp only [show Y 0 = fun _ _ => 0 from funext fun w => funext (hz w)]
              exact ae_of_all _ fun _ => continuous_const.isCadlag
    | succ m => exact h.2.2.1 m
  · intro f hf hb hc
    exact (tendsto_add_atTop_iff_nat 1).mp (h.2.2.2.2 f hf hb hc)

/-- The state one is adjoined to the indexed family as a constant
cemetery chain. -/
theorem isChain_const_perimeterOne {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    IsChain (perimeterKernel hq rule) 1 (fun _ _ => 1) μ := by
  have hp : perimeterKernel hq rule 1 1 = 1 := by
    rw [← (perimeterKernel hq rule 1).tsum_coe, tsum_eq_single 1]
    exact fun k hk => perimeterKernel_one_apply_of_ne hq rule hk
  apply isChain_of_prefix_le (fun _ => measurable_const) (ae_of_all _ fun _ => rfl)
  intro k x y
  by_cases hy : y = 1
  · subst y
    by_cases hx : x k = 1
    · simp [hx, hp]
    · have he : {w : Ω | (∀ i ≤ k, (1 : ℕ+) = x i) ∧ (1 : ℕ+) = 1} = ∅ := by
        ext w
        exact ⟨fun h => hx (h.1 k le_rfl).symm, False.elim⟩
      rw [he, measure_empty]
      exact zero_le
  · simp [Ne.symm hy]

/-- Once the distinguished perimeters satisfy the exact chain law, the
invariance principles give their convergence with the original half-perimeter
and clock. The auxiliary chain at one is used only to fill the indexing domain. -/
theorem tendstoInLaw_of_perimeterChain
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {Ω : Type*} {W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ℕ → Measure Ω} {P : ℕ → Ω → ℕ}
    (hμ : ∀ l, 0 < l → IsProbabilityMeasure (μ l))
    (hX : ∀ l, 0 < l → IsChain (perimeterKernel hq rule) (Nat.succPNat l)
      (fun k w => Nat.succPNat (P k w)) (μ l))
    {ν : Measure W} {ξ : W → Path} {ζ : W → ℝ≥0∞}
    {ch : Characteristics} (hξ : IsDriver ch ξ ζ ν) (hσ : ch.sigmaSq = 0)
    (hk : ch.killing = 0)
    (hP : perimeterJumpMeasure rule c θ = ENNReal.ofReal (cq c θ) • ch.levy)
    (hb : perimeterDrift rule c θ = packageDrift (cq c θ) ch)
    (hup : rule = .infinite → ¬ DriftsToBot (fun t w => ξ w ((cq c θ).toNNReal * t)) ν)
    (hdown : rule ≠ .infinite → DriftsToBot (fun t w => ξ w ((cq c θ).toNNReal * t)) ν) :
    PlanarMapsGrowthFragmentations.TendstoInLaw atTop μ
      (fun l w t => (P ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ w : ℝ) / l) ν
      (fun w t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))) := by
  let μ' (n : ℕ+) := μ (max 1 ((n : ℕ) - 1))
  let P' (l k : ℕ) (w : Ω) := if l = 0 then 0 else P k w
  let X' (n : ℕ+) (k : ℕ) (w : Ω) := Nat.succPNat (P' ((n : ℕ) - 1) k w)
  let (n : ℕ+) : IsProbabilityMeasure (μ' n) := hμ _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  let : IsProbabilityMeasure ν := hξ.isProbabilityMeasure
  have hzero : Nat.succPNat 0 = 1 := Subtype.ext rfl
  have hchain (n : ℕ+) : IsChain (perimeterKernel hq rule) n (X' n) (μ' n) := by
    let l := (n : ℕ) - 1
    have hn : n = Nat.succPNat l := by
      apply Subtype.ext
      change (n : ℕ) = l + 1
      have := n.pos
      dsimp [l]
      omega
    by_cases hl : l = 0
    · have hnx : n = 1 := by simpa only [hl, hzero] using hn
      have hx : X' n = fun _ _ => 1 := by
        funext k w
        change Nat.succPNat (if l = 0 then 0 else P k w) = 1
        simp only [hl, ite_true, hzero]
      rw [hx, hnx]
      exact isChain_const_perimeterOne hq rule (μ' 1)
    · have hμn : μ' n = μ l := by
        exact congrArg μ (max_eq_right (Nat.one_le_iff_ne_zero.mpr hl))
      have hx : X' n = fun k w => Nat.succPNat (P k w) := by
        funext k w
        change Nat.succPNat (if l = 0 then 0 else P k w) = _
        rw [ite_eq_right hl]
      rw [hx, hμn, hn]
      exact hX l (Nat.pos_of_ne_zero hl)
  let ρ := ChainBasic.canonicalPNatMeasure (perimeterKernel hq rule)
  let Y (_ : ℕ+) (k : ℕ) (z : ℕ → ℕ+) := z k
  let F (n : ℕ+) (w : Ω) (k : ℕ) := X' n k w
  have hF (n : ℕ+) : Measurable (F n) := Measurable.of_eval (hchain n).measurable
  have hY (n : ℕ+) : IsChain (perimeterKernel hq rule) n (Y n) (ρ n) :=
    ChainBasic.isChain_canonicalPNatMeasure _ _
  have hρ (n : ℕ+) : (μ' n).map (F n) = ρ n := by
    have hh := ChainBasic.IsChain.map_eq_map (hchain n) (hY n)
    change (μ' n).map (F n) = (ρ n).map (fun z k => z k) at hh
    simpa only [show (fun (z : ℕ → ℕ+) k => z k) = id from rfl, Measure.map_id] using hh
  have hh := tendstoInLaw_perimeterSetting_of_direction hq rule
    (perimeterSetting hq rule (fun _ => inferInstance) hY hξ hσ hP hb) hup hdown
  have h : TendstoInLaw atTop μ' (fun n => rescaled (shiftedScale θ) n (X' n)) ν
      (fun w => lamperti θ (fun t => ξ w ((cq c θ).toNNReal * t))) := by
    have hm (n : ℕ+) (t : ℝ≥0) : Measurable (fun z => rescaled (shiftedScale θ) n (Y n) z t) := by
      unfold rescaled
      exact (measurable_of_countable (fun k : ℕ+ => (k : ℝ) / (n : ℝ))).comp
        (measurable_pi_apply (X := fun _ : ℕ => ℕ+) _)
    refine ⟨fun n => ⟨fun t => ((hm n t).comp (hF n)).aemeasurable, aemeasurable_const⟩,
      hh.2.1, ?_, hh.2.2.2.1, ?_⟩
    · intro n
      have hc := hh.2.2.1 n
      rw [← hρ] at hc
      exact ae_of_ae_map (hF n).aemeasurable hc
    · intro f hf hb hc
      have he (n : ℕ+) :
          (∫ z, f (rescaled (shiftedScale θ) n (Y n) z, ()) ∂ρ n) =
            ∫ w, f (rescaled (shiftedScale θ) n (X' n) w, ()) ∂μ' n := by
        rw [← hρ, integral_map (hF n).aemeasurable]
        · rfl
        · exact (hf.comp ((Measurable.of_eval (hm n)).prodMk measurable_const)).aestronglyMeasurable
      simpa only [he] using hh.2.2.2.2 f hf hb hc
  have h' := (tendstoInLawJoint_congr_ae (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    ((ae_lamperti_accelerate_eq_cellProcess hq hξ hk).mono fun _ he => funext he)
    EventuallyEq.rfl).mp h
  let a (m : ℕ) := Nat.succPNat (m + 1)
  have ha' : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b : ℕ)] with m hm
    change (b : ℕ) ≤ m + 1 + 1
    omega
  have hr : PlanarMapsGrowthFragmentations.TendstoInLaw atTop (fun m => μ' (a m))
      (fun m => rescaled (shiftedScale θ) (a m) (X' (a m))) ν
      (fun w t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))) :=
    ⟨fun m => h'.1 (a m), h'.2.1, fun m => h'.2.2.1 (a m), h'.2.2.2.1,
      fun f hf hb hc => (h'.2.2.2.2 f hf hb hc).comp ha'⟩
  have hs := tendstoInLaw_unshift_perimeter (tendsto_add_atTop_nat 1)
    (P := fun m w t => P ⌊((m + 1 : ℕ) : ℝ) ^ θ * (t : ℝ)⌋₊ w)
    (by
      convert hr using 1
      ext m w t
      unfold rescaled
      change _ = (↑(P' ((m + 1 + 1) - 1)
        ⌊shiftedScale θ (m + 1 + 1) * (t : ℝ)⌋₊ w + 1) : ℝ) / ↑(m + 1 + 1)
      rw [Nat.add_sub_cancel, shiftedScale_succ θ (Nat.zero_lt_succ m)]
      simp only [P', Nat.succ_ne_zero, ite_false, Nat.cast_succ])
  apply PlanarMapsGrowthFragmentations.D61.tendstoInLaw_iff.mpr
  apply tendstoInLaw_of_succ_perimeter (fun _ _ => by simp)
  have he (m : ℕ) : μ' (a m) = μ (m + 1) := by
    change μ (max 1 ((m + 1 + 1) - 1)) = μ (m + 1)
    rw [Nat.add_sub_cancel, max_eq_right (Nat.succ_pos _)]
  simpa only [he] using PlanarMapsGrowthFragmentations.D61.tendstoInLaw_iff.mp hs

end GrowthFragmentationMartingales.P66
