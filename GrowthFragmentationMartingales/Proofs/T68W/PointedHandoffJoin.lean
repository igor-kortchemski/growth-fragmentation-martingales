/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalSuccessor
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffClock
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoff

public section

open Set Function Filter MeasureTheory PlanarMapsGrowthFragmentations BGW.Skorokhod
open PlanarMapsGrowthFragmentations.PeelingD2 GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- Activation date, surviving mass, and stopped tagged prefix. -/
abbrev HandoffParent := ℝ≥0 × ℝ × CadlagPath ℝ

private def handoffProjection (D : ℕ) (z : cutoffAddresses (D + 1) → ℝ)
    (a : cutoffAddresses D) : ℝ :=
  (if a.val = [] then z ((cutoffAddresses_succ_equiv D).symm none) else 0) +
    z ((cutoffAddresses_succ_equiv D).symm (some (false, a)))

private theorem continuous_handoffProjection (D : ℕ) : Continuous (handoffProjection D) := by
  apply continuous_pi
  intro a
  unfold handoffProjection
  split_ifs
  · exact (continuous_apply _).add (continuous_apply _)
  · exact continuous_const.add (continuous_apply _)

private def handoffJoinData (D : ℕ) (z : HandoffParent × CadlagPath (cutoffAddresses D → ℝ)) :
    RestartJoinData D :=
  ((true, z.1.1, fun _ => z.1.2.1, z.1.2.2), z.2, ⟨0, IsCadlag.const⟩)

private theorem continuous_handoffJoinData (D : ℕ) : Continuous (handoffJoinData D) :=
  (continuous_const.prodMk (continuous_fst.fst.prodMk
    ((continuous_pi fun _ => continuous_fst.snd.fst).prodMk continuous_fst.snd.snd))).prodMk
      (continuous_snd.prodMk continuous_const)

/-- Restore the tagged prefix at the empty address and put the
ordinary continuation into its original addresses. -/
noncomputable def joinedHandoffPath (θ : ℝ) (D : ℕ)
    (z : HandoffParent × CadlagPath (cutoffAddresses D → ℝ)) : CadlagPath (cutoffAddresses D → ℝ) :=
  ⟨handoffProjection D ∘ joinedRestartPath θ D (handoffJoinData D z),
    (joinedRestartPath θ D (handoffJoinData D z)).isCadlag.continuous_comp
      (continuous_handoffProjection D)⟩

theorem joinedHandoffPath_apply (θ : ℝ) (D : ℕ)
    (z : HandoffParent × CadlagPath (cutoffAddresses D → ℝ)) (t : ℝ≥0) (a : cutoffAddresses D) :
    joinedHandoffPath θ D z t a =
      (if a.val = [] then z.1.2.2 t else 0) +
        (if z.1.1 ≤ t then z.1.2.1 * z.2 ((z.1.2.1 ^ (1 - θ)).toNNReal * (t - z.1.1)) a else 0) := by
  change handoffProjection D (joinedRestartReadout θ D (handoffJoinData D z) t) a = _
  simp only [handoffProjection, joinedRestartReadout, Equiv.apply_symm_apply, handoffJoinData,
    ite_true, restartAgePath, Bool.false_eq_true, ite_false, fromBirthPath]
  apply congrArg ((if a.val = [] then z.1.2.2 t else 0) + ·)
  split_ifs with ht
  · exact congrArg (fun w : cutoffAddresses D → ℝ => w a) (ite_eq_left ht)
  · exact congrArg (fun w : cutoffAddresses D → ℝ => w a) (ite_eq_right ht)

theorem measurable_joinedHandoffPath (θ : ℝ) (D : ℕ) : Measurable (joinedHandoffPath θ D) := by
  apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro r
  let J := joinedRestartPath θ D ∘ handoffJoinData D
  have hm : Measurable J :=
    (measurable_joinedRestartPath θ D).comp (continuous_handoffJoinData D).measurable
  change Measurable (fun z => handoffProjection D (J z (Real.toNNReal r)))
  exact (continuous_handoffProjection D).measurable.comp ((CadlagPath.measurable_eval _).comp hm)

private theorem same_address_mesh_scale (θ : ℝ) (p l : ℕ) :
    Real.toNNReal (((l : ℝ) ^ (θ - 1)) / ((p : ℝ) ^ (θ - 1))) =
      Real.toNNReal (((p : ℝ) / l) ^ (1 - θ)) := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  rw [Real.div_rpow hp hl, show 1 - θ = -(θ - 1) by ring, Real.rpow_neg hp, Real.rpow_neg hl,
    inv_div_inv]

/-- The measured height prefix and the continuation perimeter, in
ambient time and mass units. -/
@[expose] noncomputable def heightHandoffParent (θ : ℝ) (l r p : ℕ) (P : ℕ → List Bool → ℝ) : HandoffParent :=
  (Real.toNNReal ((r : ℝ) / (l : ℝ) ^ (θ - 1)), (p : ℝ) / l,
    ⟨K4Clocks.natFloorPath ((l : ℝ) ^ (θ - 1)) (fun h => if h < r then P h [] else 0),
      K4Clocks.isCadlag_natFloorPath _ (by positivity) _⟩)

/-- At every finite depth the restored height observation is the
same-address join of the stopped prefix and the ordinary continuation. -/
theorem sampledMarkedPath_restore_eq_joinedHandoffPath
    (θ : ℝ) (D : ℕ) {l r p : ℕ} (hl : 0 < l) (hr : 0 < r) (hp : 0 < p)
    (P : ℕ → List Bool → ℝ)
    (hP : ∀ h < r, ∀ a ≠ [], P h a = 0)
    (Z : RetainedMarkedReadout) :
    let V := heightHandoffParent θ l r p P
    sampledMarkedPath θ l D (restoreRestartPrefix r P (scaleMarkedReadoutMass ((p : ℝ) / l) Z)) =
      joinedHandoffPath θ D (V, sampledMarkedPath θ p D Z) := by
  intro V
  apply CadlagPath.ext
  intro t
  funext a
  rw [joinedHandoffPath_apply]
  have hscale := congrFun (sampleMarkedBinary_ambientize D θ hl hp hr Z t) a
  rw [same_address_mesh_scale] at hscale
  have hL : 0 < (l : ℝ) ^ (θ - 1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _
  have hdate : r ≤ ⌊(l : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ ↔ V.1 ≤ t := by
    rw [Nat.le_floor_iff' hr.ne', ← NNReal.coe_le_coe]
    change _ ↔ (Real.toNNReal ((r : ℝ) / (l : ℝ) ^ (θ - 1)) : ℝ) ≤ t
    rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hL.le), div_le_iff₀ hL, mul_comm (t : ℝ)]
  by_cases ht : V.1 ≤ t
  · have hh := hdate.mpr ht
    rw [ite_eq_left ht]
    change sampleMarkedBinary θ l D
      (restoreRestartPrefix r P (scaleMarkedReadoutMass ((p : ℝ) / l) Z)) t a =
        (if a.val = [] then _ else 0) +
          ((p : ℝ) / l) * sampleMarkedBinary θ p D Z
            ((((p : ℝ) / l) ^ (1 - θ)).toNNReal * (t - V.1)) a
    have hz : (V.2.2 t : ℝ) = 0 := by
      change (if ⌊(l : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ < r then P _ [] else 0) = 0
      rw [ite_eq_right hh.not_gt]
    rw [hz, ite_self, zero_add]
    change sampleMarkedBinary θ l D
      (ambientizeMarkedReadout r (scaleMarkedReadoutMass ((p : ℝ) / l) Z)) t a = _ at hscale
    rw [fromBirthPath, ite_eq_left (show Real.toNNReal ((r : ℝ) / (l : ℝ) ^ (θ - 1)) ≤ t from ht),
      Pi.smul_apply, smul_eq_mul] at hscale
    simpa only [V, heightHandoffParent, sampleMarkedBinary, restoreRestartPrefix, ite_eq_right hh.not_gt] using hscale
  · have hh := lt_of_not_ge (hdate.not.mpr ht)
    rw [ite_eq_right ht, add_zero]
    let h := ⌊(l : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊
    have H₁ : sampledMarkedPath θ l D
        (restoreRestartPrefix r P (scaleMarkedReadoutMass ((p : ℝ) / l) Z)) t a = P h a.val := by
      change (restoreRestartPrefix r P (scaleMarkedReadoutMass ((p : ℝ) / l) Z)).1 h a.val = P h a.val
      simp only [restoreRestartPrefix, ite_eq_left (show h < r from hh)]
    have H₂ : V.2.2 t = P h [] := by
      change (if h < r then P h [] else 0) = P h []
      rw [ite_eq_left hh]
    rw [H₁]
    change P h a.val = if a.val = [] then V.2.2 t else 0
    rw [H₂]
    split_ifs with ha
    · rw [ha]
    · exact hP _ hh _ ha

/-- On a stopped handoff cylinder all tests of the actual finite-depth
map path are tests of the join with an ordinary child observation. -/
theorem lintegral_joinedHandoff_on_cylinder
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) (E : PointedRootHandoffCylinder l cutoff) :
    ∃ (r n p i : ℕ) (V : ℕ → List Bool → ℝ), 0 < r ∧ 0 < p ∧
      (∀ u ∈ E.val, FirstSettled u.map r n ∧ slotHalfPerim layerAlgorithm u.map n i = p ∧
        retainedSlotAddress layerAlgorithm u.map cutoff n i = some [] ∧
        (∃ j, pointedSlot layerAlgorithm u n j ∧ PointedRootHandoffStop cutoff u n j) ∧
        (∀ c, (layerAlgorithm.explore u.map n).holes[i]? = some c → ∀ e ∈ c,
          exploredHeight (layerAlgorithm.explore u.map n) (u.map.edge e) = (r : WithTop ℕ)) ∧
        ∀ h < r, ∀ a, retainedLabelAt l cutoff h u.map a = V h a) ∧
      ∀ (D : ℕ) (F : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞), Measurable F →
        (∫⁻ u in E.val, F ((pairPath (fun (u : PMap) t (a : cutoffAddresses D) =>
          retainedLabelPathAt θ cutoff l u.map t a.val) (fun _ => ()) u).1)
          ∂pointedBoltzmannLaw q l) =
          pointedBoltzmannLaw q l E.val *
            ∫⁻ z : BinaryDepthObservation D, F (joinedHandoffPath θ D (heightHandoffParent θ l r p V, z.1))
              ∂(ordinaryBinaryDepthObservationLaw hq D p cutoff : Measure _) := by
  obtain ⟨r, n, p, i, V, hp, hr, hpre, hV, htest⟩ :=
    lintegral_pointedRootHandoff_ordinaryBinaryDepthObservation hq hl E
  refine ⟨r, n, p, i, V, hr, hp, fun u hu => ⟨(hV u hu).1, (hV u hu).2.1, (hV u hu).2.2.1, (hV u hu).2.2.2.1, (hV u hu).2.2.2.2.1, (hV u hu).2.2.2.2.2.1⟩, ?_⟩
  intro D F hF
  let G (z : BinaryDepthObservation D) := F (joinedHandoffPath θ D (heightHandoffParent θ l r p V, z.1))
  have hG : Measurable G := hF.comp ((measurable_joinedHandoffPath θ D).comp
    (measurable_const.prodMk measurable_fst))
  refine Eq.trans ?_ (htest D G hG)
  apply lintegral_congr_ae
  have hE : MeasurableSet E.val := trivial
  filter_upwards [ae_restrict_mem (μ := pointedBoltzmannLaw q l) hE,
    ae_mono Measure.restrict_le_self (ae_pointedBoltzmann_finiteDart q l)] with u hu hf
  let : Finite u.map.Dart := hf
  let Z := retainedMarkedReadout l cutoff 0 0 [] u.map
  let Y := recoverRestartObservation r ((l : ℝ) / p) Z
  have hrest : Z = restoreRestartPrefix r V (scaleMarkedReadoutMass ((p : ℝ) / l) Y) :=
    (hV u hu).2.2.2.2.2.2
  have hpath :
      (pairPath (fun (u : PMap) t (a : cutoffAddresses D) =>
        retainedLabelPathAt θ cutoff l u.map t a.val) (fun _ => ()) u).1 =
      sampledMarkedPath θ l D Z := by
    change CadlagPath.ofFun (fun t (a : cutoffAddresses D) =>
      retainedLabelPathAt θ cutoff l u.map t a.val) = sampledMarkedPath θ l D Z
    have H := sampleMarkedBinary_eq_retainedLabelPathAt θ l cutoff D u.map
    have HZ : finiteRetainedMarkedReadout l cutoff u.map = Z := by
      simp only [Z, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt, ite_eq_left hf]
    rw [HZ] at H
    rw [← H]
    apply CadlagPath.ext
    intro t
    exact congrFun (CadlagPath.coe_ofFun (sampledMarkedPath θ l D Z).isCadlag) t
  change F _ = F (joinedHandoffPath θ D (heightHandoffParent θ l r p V, sampledMarkedPath θ p D Y))
  rw [hpath]
  calc
    _ = F (sampledMarkedPath θ l D (restoreRestartPrefix r V (scaleMarkedReadoutMass ((p : ℝ) / l) Y))) :=
      congrArg (fun z => F (sampledMarkedPath θ l D z)) hrest
    _ = _ := congrArg F (sampledMarkedPath_restore_eq_joinedHandoffPath θ D hl hr hp V hpre Y)

/-- Conditional on a matched handoff history, convergence of its one
ordinary continuation is enough for weak tests of the splice. -/
theorem tendsto_joinedHandoffPath
    (θ : ℝ) (D : ℕ) {P : ℕ → HandoffParent} {Q : HandoffParent}
    (hP : Tendsto P atTop (𝓝 Q)) (hs : 0 < Q.1) (hm : 0 < Q.2.1)
    {b : ℝ} (hb : 0 < b)
    (hlive : ∀ t < Q.1, b ≤ Q.2.2 t) (hstop : ∀ t ≥ Q.1, Q.2.2 t = 0)
    (hlive' : ∀ᶠ n in atTop, ∀ t < (P n).1, b ≤ (P n).2.2 t)
    (hstop' : ∀ᶠ n in atTop, (P n).2.2 (P n).1 = 0)
    {f : ℕ → CadlagPath (cutoffAddresses D → ℝ)} {g : CadlagPath (cutoffAddresses D → ℝ)}
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => joinedHandoffPath θ D (P n, f n)) atTop (𝓝 (joinedHandoffPath θ D (Q, g))) := by
  let z := handoffJoinData D (Q, g)
  have hz : Tendsto (fun n => handoffJoinData D (P n, f n)) atTop (𝓝 z) :=
    (continuous_handoffJoinData D).continuousAt.tendsto.comp (hP.prodMk_nhds hf)
  have hsep (i j : cutoffAddresses D) (t : ℝ≥0) (_ : Q.1 < t) :
      drop (fun r => fromBirthPath Q.1 (restartAgePath θ D z false) r i) t = 0 ∨
      drop (fun r => fromBirthPath Q.1 (restartAgePath θ D z true) r j) t = 0 := by
    right
    have hzero : (fun r => fromBirthPath Q.1 (restartAgePath θ D z true) r j) = 0 := by
      funext r
      have hR : restartAgePath θ D z true = 0 := by
        funext q v
        change Q.2.1 * (0 : ℝ) = 0
        exact mul_zero _
      rw [hR]
      by_cases hr : Q.1 ≤ r
      · rw [fromBirthPath, ite_eq_left hr]
        rfl
      · rw [fromBirthPath, ite_eq_right hr]
        rfl
    rw [hzero, drop, show (0 : Path) t = 0 from rfl, sub_zero]
    by_cases h : t = 0
    · rw [h, leftLim_eq_of_isBot isBot_zero]
      rfl
    · let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h⟩
      exact leftLim_eq_of_tendsto tendsto_const_nhds
  have H := tendsto_joinedRestartPath_of_split θ D hz rfl hs (fun _ => hm) hb hlive hstop
    hlive' hstop' hsep
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  exact (CadlagPath.tendsto_nhds_iff_j1Tendsto.mp H).comp_continuous
    (joinedRestartPath θ D z).isCadlag (continuous_handoffProjection D)

/-- The diagonal ordinary laws can be integrated conditionally at
the random inherited perimeters of the handoff coupling. -/
theorem tendsto_lintegral_joinedHandoffPath
    {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    (θ : ℝ) (D : ℕ)
    (Q : ℕ → ℕ → ProbabilityMeasure (BinaryDepthObservation D))
    (R : ℝ → ProbabilityMeasure (BinaryDepthObservation D)) {S : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    {p k : ℕ → W → ℕ} {a : W → ℝ} (hp : ∀ n, Measurable (p n)) (hk : ∀ n, Measurable (k n))
    {P : ℕ → W → HandoffParent} {V : W → HandoffParent} (hP : ∀ n, Measurable (P n))
    (hmatch : ∀ᵐ w ∂μ, a w ∈ S ∧ Tendsto (fun n => p n w) atTop atTop ∧
      Tendsto (fun n => (k n w : ℝ) / p n w) atTop (𝓝 (a w)) ∧
      Tendsto (fun n => P n w) atTop (𝓝 (V w)) ∧ 0 < (V w).1 ∧ 0 < (V w).2.1 ∧
      ∃ b > (0 : ℝ), (∀ t < (V w).1, b ≤ (V w).2.2 t) ∧ (∀ t ≥ (V w).1, (V w).2.2 t = 0) ∧
        (∀ᶠ n in atTop, ∀ t < (P n w).1, b ≤ (P n w).2.2 t) ∧
        (∀ᶠ n in atTop, (P n w).2.2 (P n w).1 = 0))
    {f : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞}
    (hf : Continuous f) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hfC : ∀ z, f z ≤ C) :
    Tendsto (fun n => ∫⁻ w, ∫⁻ z, f (joinedHandoffPath θ D (P n w, z.1))
      ∂(Q (p n w) (k n w) : Measure (BinaryDepthObservation D)) ∂μ)
      atTop (𝓝 (∫⁻ w, ∫⁻ z, f (joinedHandoffPath θ D (V w, z.1))
        ∂(R (a w) : Measure (BinaryDepthObservation D)) ∂μ)) := by
  let E := BinaryDepthObservation D
  let F (n : ℕ) (w : W) (z : E) := f (joinedHandoffPath θ D (P n w, z.1))
  let G (w : W) (z : E) := f (joinedHandoffPath θ D (V w, z.1))
  have hF (n : ℕ) : Measurable (fun z : W × E => F n z.1 z.2) :=
    hf.measurable.comp ((measurable_joinedHandoffPath θ D).comp
      (((hP n).comp measurable_fst).prodMk measurable_snd.fst))
  have hG (w : W) : Measurable (G w) :=
    hf.measurable.comp ((measurable_joinedHandoffPath θ D).comp
      (measurable_const.prodMk measurable_fst))
  have hObs (n : ℕ) : Measurable (fun w => ∫⁻ z, F n w z ∂(Q (p n w) (k n w) : Measure E)) := by
    let obs (w : W × (ℕ × ℕ)) := ∫⁻ z, F n w.1 z ∂(Q w.2.1 w.2.2 : Measure E)
    have ho : Measurable obs := by
      apply measurable_from_prod_countable_left
      intro v
      exact Measurable.lintegral_prod_right' (ν := (Q v.1 v.2 : Measure E)) (hF n)
    exact ho.comp (measurable_id.prodMk ((hp n).prodMk (hk n)))
  apply tendsto_lintegral_conditional_join
    (fun n _ => (hF n).comp (measurable_const.prodMk measurable_id)) hG hObs hC
    (fun _ _ _ => hfC _)
  filter_upwards [hmatch] with w ⟨hb, hp, hk, hPar, hs, hm, b, hb', ht, ht', hn, hn'⟩
  refine ⟨hQ _ _ hb hp hk, ae_of_all _ fun z u hu => ?_⟩
  exact hf.continuousAt.tendsto.comp
    (tendsto_joinedHandoffPath θ D hPar hs hm hb' ht ht' hn hn' (continuous_fst.continuousAt.tendsto.comp hu))

/-- Conditional handoff tests on the countable stopped histories
integrate to tests of the original pointed depth observation. At
histories with no handoff the test uses the observed path directly. -/
theorem exists_integral_joinedHandoff_on_pointed_histories
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) :
    let Codes := PointedRootHandoffCylinder l cutoff
    let μ := pointedBoltzmannLaw q l
    ∃ (H : PMap → Unit ⊕ Codes) (_ : Measurable H)
      (r n p i : Codes → ℕ) (V : Codes → ℕ → List Bool → ℝ),
      (∀ E, 0 < r E ∧ 0 < p E) ∧
      (∀ᵐ u ∂μ, (∀ E, H u = Sum.inr E ↔ u ∈ E.val) ∧
        (H u ≠ Sum.inl () ↔ ∃ n j, (Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j) ∧
          PointedRootHandoffStop cutoff u n j)) ∧
      (∀ E u, u ∈ E.val → FirstSettled u.map (r E) (n E) ∧
        slotHalfPerim layerAlgorithm u.map (n E) (i E) = p E ∧
        retainedSlotAddress layerAlgorithm u.map cutoff (n E) (i E) = some [] ∧
        (∃ j, pointedSlot layerAlgorithm u (n E) j ∧ PointedRootHandoffStop cutoff u (n E) j) ∧
        (∀ c, (layerAlgorithm.explore u.map (n E)).holes[i E]? = some c → ∀ e ∈ c,
          exploredHeight (layerAlgorithm.explore u.map (n E)) (u.map.edge e) = (r E : WithTop ℕ)) ∧
        ∀ h < r E, ∀ a, retainedLabelAt l cutoff h u.map a = V E h a) ∧
      ∀ (D : ℕ) (F : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞), Measurable F →
        let Y (u : PMap) := (pairPath (fun (u : PMap) t (a : cutoffAddresses D) =>
          retainedLabelPathAt θ cutoff l u.map t a.val) (fun _ => ()) u).1
        let J (E : Codes) :=
          ∫⁻ z : BinaryDepthObservation D,
            F (joinedHandoffPath θ D (heightHandoffParent θ l (r E) (p E) (V E), z.1))
            ∂(ordinaryBinaryDepthObservationLaw hq D (p E) cutoff : Measure _)
        let test (u : PMap) := (H u).elim (fun _ => F (Y u)) J
        Measurable test ∧ (∫⁻ u, test u ∂μ) = ∫⁻ u, F (Y u) ∂μ := by
  intro Codes μ
  obtain ⟨H,hH,hcode⟩ := exists_measurable_pointedRootHandoff_code q l cutoff
  choose r n p i V hr hp hdata hj using fun E : Codes => lintegral_joinedHandoff_on_cylinder hq hl E
  refine ⟨H,hH,r,n,p,i,V,fun E => ⟨hr E,hp E⟩,hcode,hdata,?_⟩
  intro D F hF Y J test
  refine ⟨fun _ _ => trivial, ?_⟩
  let : MeasurableSingletonClass (Unit ⊕ Codes) :=
    ⟨fun i => measurableSet_sum_iff.mpr (by cases i <;> simp)⟩
  let C (i : Unit ⊕ Codes) := H ⁻¹' {i}
  have hC (i : Unit ⊕ Codes) : MeasurableSet (C i) := hH (measurableSet_singleton i)
  have hCd : Pairwise (Disjoint on C) := fun _ _ hij =>
    disjoint_left.2 fun u hi hj => hij ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj))
  have hu : ⋃ i, C i = univ := eq_univ_of_forall fun u => mem_iUnion.2 ⟨H u, rfl⟩
  conv_lhs => rw [← (Measure.restrict_univ (μ := μ)), ← hu, lintegral_iUnion hC hCd]
  conv_rhs => rw [← (Measure.restrict_univ (μ := μ)), ← hu, lintegral_iUnion hC hCd]
  congr 1
  funext i
  cases i with
  | inl v =>
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hC (.inl v))] with u hu
    have he : H u = Sum.inl v := mem_singleton_iff.mp hu
    simp only [test, he, Sum.elim_inl]
  | inr E =>
    have he : C (.inr E) =ᵐ[μ] E.val := hcode.mono fun u hu => propext (hu.1 E)
    rw [Measure.restrict_congr_set he]
    calc
      _ = ∫⁻ _, J E ∂μ.restrict E.val := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet E.val from trivial),
          ae_restrict_of_ae hcode] with u hu h
        simp only [test, (h.1 E).mpr hu, Sum.elim_inr]
      _ = μ E.val * J E := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ = _ := (hj E D F hF).symm

end GrowthFragmentationMartingales.T68W
