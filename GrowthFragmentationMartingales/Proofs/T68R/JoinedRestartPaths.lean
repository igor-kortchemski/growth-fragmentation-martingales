/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalJoin
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryStopCases
public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- The stopped parent and the data of its possible retained split. -/
abbrev StoppedRestartParent := Bool × ℝ≥0 × (Bool → ℝ) × CadlagPath ℝ

/-- A pair of restart paths, together with the common activation and
the two masses in the original units. The activity bit records
whether the stopped parent produced a retained double split. -/
abbrev RestartJoinData (D : ℕ) :=
  StoppedRestartParent ×
    (CadlagPath (cutoffAddresses D → ℝ) × CadlagPath (cutoffAddresses D → ℝ))

@[expose] noncomputable def restartAgePath (θ : ℝ) (D : ℕ) (d : RestartJoinData D)
    (b : Bool) (t : ℝ≥0) : cutoffAddresses D → ℝ :=
  d.1.2.2.1 b •
    (if b then d.2.2 else d.2.1) ((d.1.2.2.1 b ^ (1 - θ)).toNNReal * t)

/-- Read the stopped parent or the activated subtree at each successor
address. Inactive histories have no proper coordinates. -/
@[expose] noncomputable def joinedRestartReadout (θ : ℝ) (D : ℕ) (d : RestartJoinData D)
    (t : ℝ≥0) (a : cutoffAddresses (D + 1)) : ℝ :=
  match cutoffAddresses_succ_equiv D a with
  | none => d.1.2.2.2 t
  | some (b, i) => if d.1.1 then fromBirthPath d.1.2.1 (restartAgePath θ D d b) t i else 0

private theorem restartAgePath_isCadlag (θ : ℝ) (D : ℕ) (d : RestartJoinData D)
    (b : Bool) : IsCadlag (restartAgePath θ D d b) :=
  (isCadlag_mul_time (if b then d.2.2 else d.2.1).isCadlag _).continuous_comp
    (show Continuous (fun v : cutoffAddresses D → ℝ => d.1.2.2.1 b • v) from
      (continuous_const (y := d.1.2.2.1 b)).smul
        (continuous_id : Continuous (id : (cutoffAddresses D → ℝ) → cutoffAddresses D → ℝ)))

theorem joinedRestartReadout_isCadlag (θ : ℝ) (D : ℕ) (d : RestartJoinData D) :
    IsCadlag (joinedRestartReadout θ D d) := by
  have H (a : cutoffAddresses (D + 1)) : IsCadlag (fun t => joinedRestartReadout θ D d t a) := by
    unfold joinedRestartReadout
    cases h : cutoffAddresses_succ_equiv D a with
    | none => exact d.1.2.2.2.isCadlag
    | some z =>
      obtain ⟨b, i⟩ := z
      by_cases h : d.1.1 = true
      · simp only [ite_eq_left h]
        have hi : IsCadlag (fun t => restartAgePath θ D d b t i) :=
          (restartAgePath_isCadlag θ D d b).continuous_comp (continuous_apply i)
        have he : (fun t => fromBirthPath d.1.2.1 (restartAgePath θ D d b) t i) =
            Corollary19Node.fromBirth d.1.2.1 (fun t => restartAgePath θ D d b t i) := by
          funext t
          simp only [fromBirthPath, Corollary19Node.fromBirth, ite_apply, Pi.zero_apply]
        rw [he]
        exact Corollary19Node.isCadlag_fromBirth _ hi
      · simp only [ite_eq_right h]
        exact IsCadlag.const
  refine ⟨fun t => continuousWithinAt_pi.mpr fun i => (H i).isRightContinuous t, fun t => ?_⟩
  choose v hv using fun i => (H i).tendsto_nhdsLT t
  exact ⟨v, tendsto_pi_nhds.mpr hv⟩

/-- The joined path as a càdlàg observation for weak-convergence tests. -/
@[expose] noncomputable def joinedRestartPath
    (θ : ℝ) (D : ℕ) (d : RestartJoinData D) : CadlagPath (cutoffAddresses (D + 1) → ℝ) :=
  ⟨joinedRestartReadout θ D d, joinedRestartReadout_isCadlag θ D d⟩

theorem measurable_joinedRestartPath (θ : ℝ) (D : ℕ) :
    Measurable (joinedRestartPath θ D) := by
  apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro a
  change Measurable (fun d => joinedRestartReadout θ D d (Real.toNNReal r) a)
  unfold joinedRestartReadout
  cases h : cutoffAddresses_succ_equiv D a with
  | none =>
    exact (CadlagPath.measurable_eval _).comp measurable_fst.snd.snd.snd
  | some z =>
    obtain ⟨b, i⟩ := z
    let s (d : RestartJoinData D) := d.1.2.1
    let x (d : RestartJoinData D) := d.1.2.2.1 b
    let v (d : RestartJoinData D) := (if b then d.2.2 else d.2.1)
    have hs : Measurable s := measurable_fst.snd.fst
    have hx : Measurable x := (measurable_pi_apply b).comp measurable_fst.snd.snd.fst
    have hv : Measurable v := by
      cases b
      · exact measurable_snd.fst
      · exact measurable_snd.snd
    have htime : Measurable (fun d : RestartJoinData D =>
        (x d ^ (1 - θ)).toNNReal * (Real.toNNReal r - s d)) :=
      (continuous_real_toNNReal.measurable.comp (hx.pow_const _)).mul (measurable_const.sub hs)
    have he := (measurable_pi_apply i).comp
      (CadlagPath.measurable_eval₂.comp (hv.prodMk htime))
    have hmass : Measurable (fun d => x d * v d ((x d ^ (1 - θ)).toNNReal *
        (Real.toNNReal r - s d)) i) := hx.mul he
    simp only [fromBirthPath, restartAgePath, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply]
    exact (hmass.ite (measurableSet_le hs measurable_const) measurable_const).ite
      (measurableSet_eq_fun measurable_fst.fst measurable_const) measurable_const

/-- Sequential continuity at a split. The stopped root forces each
parent clock to carry its disappearance to the common activation.
The child clocks only need to agree across the two families. -/
theorem tendsto_joinedRestartPath_of_split
    (θ : ℝ) (D : ℕ) {d : ℕ → RestartJoinData D} {z : RestartJoinData D}
    (h : Tendsto d atTop (𝓝 z)) (hsplit : z.1.1 = true)
    (hs : 0 < z.1.2.1)
    (hx : ∀ i, 0 < z.1.2.2.1 i)
    {b : ℝ} (hb : 0 < b)
    (hlive : ∀ t < z.1.2.1, b ≤ z.1.2.2.2 t)
    (hstop : ∀ t ≥ z.1.2.1, z.1.2.2.2 t = 0)
    (hlive' : ∀ᶠ n in atTop, ∀ t < (d n).1.2.1, b ≤ (d n).1.2.2.2 t)
    (hstop' : ∀ᶠ n in atTop, (d n).1.2.2.2 (d n).1.2.1 = 0)
    (hsep : ∀ (i j : cutoffAddresses D) t, z.1.2.1 < t →
      drop (fun r => fromBirthPath z.1.2.1 (restartAgePath θ D z false) r i) t = 0 ∨
      drop (fun r => fromBirthPath z.1.2.1 (restartAgePath θ D z true) r j) t = 0) :
    Tendsto (fun n => joinedRestartPath θ D (d n)) atTop (𝓝 (joinedRestartPath θ D z)) := by
  let f (i : Bool) (n : ℕ) := restartAgePath θ D (d n) i
  let g (i : Bool) := restartAgePath θ D z i
  have hAge (i : Bool) : J1Tendsto (f i) (g i) := by
    have hmass := (continuous_apply i).continuousAt.tendsto.comp
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt.tendsto.comp h)
    have hpow := continuous_real_toNNReal.continuousAt.tendsto.comp
      (((Real.continuousAt_rpow_const _ (1 - θ) (Or.inl (hx i).ne')).tendsto).comp hmass)
    have hrate : 0 < (z.1.2.2.1 i ^ (1 - θ)).toNNReal :=
      Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (hx i) _)
    have hproj : Continuous (fun d : RestartJoinData D => if i then d.2.2 else d.2.1) := by
      cases i
      · exact continuous_snd.fst
      · exact continuous_snd.snd
    have hchild := CadlagPath.tendsto_nhds_iff_j1Tendsto.mp (hproj.continuousAt.tendsto.comp h)
    have hts := hchild.timeScale hrate hpow
    have hcad := isCadlag_mul_time (if i then z.2.2 else z.2.1).isCadlag
      ((z.1.2.2.1 i ^ (1 - θ)).toNNReal)
    exact hts.comp_continuous₂ hcad hmass (continuous_fst.smul continuous_snd)
  have hc := CadlagPath.tendsto_nhds_iff_j1Tendsto.mp
    ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt.tendsto.comp h)
  have ha := (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt.tendsto.comp h
  have hflag : ∀ᶠ n in atTop, (d n).1.1 = true :=
    ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp h).eventually
      (show {true} ∈ 𝓝 z.1.1 by rw [hsplit]; exact (isOpen_discrete _).mem_nhds rfl)
  let Y (n : ℕ) (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :=
    match cutoffAddresses_succ_equiv D a with
    | none => (d n).1.2.2.2 t
    | some (i, j) => fromBirthPath (d n).1.2.1 (f i n) t j
  have H := j1Tendsto_cutoffAddresses_succ_of_stopped_parent D (f := f) (g := g)
    (P := fun n t => (d n).1.2.2.2 t) (Q := fun t => z.1.2.2.2 t) (a := fun n => (d n).1.2.1)
    (fun i j n => (restartAgePath_isCadlag θ D (d n) i).continuous_comp (continuous_apply j))
    (fun i j => (restartAgePath_isCadlag θ D z i).continuous_comp (continuous_apply j))
    hAge (fun n => (d n).1.2.2.2.isCadlag) z.1.2.2.2.isCadlag hc hs ha hb hlive hstop hlive' hstop'
    hsep (Y := Y) (Z := joinedRestartReadout θ D z)
    (fun n t i => by
      cases i with
      | none => simp only [Y, Equiv.apply_symm_apply]
      | some z => rcases z with ⟨i, j⟩; simp only [Y, Equiv.apply_symm_apply])
    (fun t i => by
      cases i with
      | none => simp only [joinedRestartReadout, Equiv.apply_symm_apply]
      | some z => rcases z with ⟨i, j⟩; simp only [joinedRestartReadout, Equiv.apply_symm_apply, hsplit, ite_true, g])
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  apply j1Tendsto_of_eventually_eq_rows H
  filter_upwards [hflag] with n hn t
  funext a
  change joinedRestartReadout θ D (d n) t a = Y n t a
  unfold joinedRestartReadout Y
  cases cutoffAddresses_succ_equiv D a with
  | none => rfl
  | some z => rcases z with ⟨i, j⟩; simp only [hn, ite_true, f]

/-- On an inactive history the joined observation is determined by the
root alone, regardless of the children's laws. -/
theorem tendsto_joinedRestartPath_of_inactive
    (θ : ℝ) (D : ℕ) {P : ℕ → StoppedRestartParent} {Q : StoppedRestartParent}
    (h : Tendsto P atTop (𝓝 Q)) (hQ : Q.1 = false)
    (u : ℕ → CadlagPath (cutoffAddresses D → ℝ) × CadlagPath (cutoffAddresses D → ℝ))
    (v : CadlagPath (cutoffAddresses D → ℝ) × CadlagPath (cutoffAddresses D → ℝ)) :
    Tendsto (fun n => joinedRestartPath θ D (P n, u n)) atTop (𝓝 (joinedRestartPath θ D (Q, v))) := by
  have hc : J1Tendsto (fun n t => (P n).2.2.2 t) Q.2.2.2 :=
    CadlagPath.tendsto_nhds_iff_j1Tendsto.mp (continuous_snd.snd.snd.continuousAt.tendsto.comp h)
  have hflag : ∀ᶠ n in atTop, (P n).1 = false :=
    (continuous_fst.continuousAt.tendsto.comp h).eventually
      (show {false} ∈ 𝓝 Q.1 by rw [hQ]; exact (isOpen_discrete _).mem_nhds rfl)
  obtain ⟨clock, hclock, hroot⟩ := hc
  apply CadlagPath.tendsto_nhds_iff_j1Tendsto.mpr
  refine ⟨clock, hclock, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hflag, Metric.tendstoUniformlyOn_iff.mp (hroot T) ε hε] with n hn hr t ht
  apply (dist_pi_lt_iff hε).2
  intro a
  change dist (joinedRestartReadout θ D (Q, v) t a)
    (joinedRestartReadout θ D (P n, u n) (clock n t) a) < ε
  unfold joinedRestartReadout
  cases cutoffAddresses_succ_equiv D a with
  | none => exact hr t ht
  | some z =>
    rcases z with ⟨i, j⟩
    simpa only [hQ, hn, Bool.false_eq_true, ite_false, dist_self] using hε

/-- The active tests use the depth induction hypothesis at each
realized pair of inherited cutoffs. The inactive tests use only the
root law. Both are averaged over the same parent coupling. -/
theorem tendsto_lintegral_joinedRestartPath
    {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    (θ : ℝ) (D : ℕ)
    (Q : ℕ → ℕ → ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit))
    (R : ℝ → ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit))
    {S : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    {p : Bool → ℕ → W → ℕ} {k : ℕ → W → ℕ} {c : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hk : ∀ n, Measurable (k n))
    {P : ℕ → W → StoppedRestartParent} {P' : W → StoppedRestartParent}
    (hP : ∀ n, Measurable (P n))
    {X : ℕ → W → CadlagPath (cutoffAddresses (D + 1) → ℝ)}
    (hX : ∀ n, Measurable (X n))
    {A : ℕ → Set W} (hA : ∀ n, MeasurableSet (A n))
    (hPlim : ∀ᵐ w ∂μ, (P' w).1 = true →
      Tendsto (fun n => P n w) atTop (𝓝 (P' w)) ∧ ∀ᶠ n in atTop, w ∈ A n)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞)
    (hf : Continuous f) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ z, f z ≤ C) :
    let E := (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
      (CadlagPath (cutoffAddresses D → ℝ) × Unit)
    let Q' (n : ℕ) (w : W) := (Q (p false n w) (k n w)).prod (Q (p true n w) (k n w))
    let R' (w : W) := (R (c false w)).prod (R (c true w))
    let J (a : StoppedRestartParent) (z : E) := joinedRestartPath θ D (a, z.1.1, z.2.1)
    (∀ᵐ w ∂μ, (P' w).1 = false →
      (∀ᶠ n in atTop, w ∉ A n) ∧ Tendsto (fun n => X n w) atTop
        (𝓝 (J (P' w) ((⟨0, IsCadlag.const⟩, ()), (⟨0, IsCadlag.const⟩, ()))))) →
    (∀ᵐ w ∂μ, (P' w).1 = true →
      (∀ i, c i w ∈ S ∧ Tendsto (fun n => p i n w) atTop atTop ∧
        Tendsto (fun n => (k n w : ℝ) / p i n w) atTop (𝓝 (c i w))) ∧
      0 < (P' w).2.1 ∧ (∀ i, 0 < (P' w).2.2.1 i) ∧
      (∃ b > (0 : ℝ),
        (∀ t < (P' w).2.1, b ≤ (P' w).2.2.2 t) ∧
        (∀ t ≥ (P' w).2.1, (P' w).2.2.2 t = 0) ∧
        (∀ᶠ n in atTop, ∀ t < (P n w).2.1, b ≤ (P n w).2.2.2 t) ∧
        (∀ᶠ n in atTop, (P n w).2.2.2 (P n w).2.1 = 0)) ∧
      (∀ᵐ z ∂(R' w : Measure E), ∀ (i j : cutoffAddresses D) t, (P' w).2.1 < t →
        drop (fun r => fromBirthPath (P' w).2.1 (restartAgePath θ D (P' w, z.1.1, z.2.1) false) r i) t = 0 ∨
        drop (fun r => fromBirthPath (P' w).2.1 (restartAgePath θ D (P' w, z.1.1, z.2.1) true) r j) t = 0)) →
    let test (n : ℕ) (w : W) (z : E) := by
      classical
      exact if w ∈ A n then f (J (P n w) z) else f (X n w)
    Tendsto (fun n => ∫⁻ w, ∫⁻ z, test n w z ∂(Q' n w : Measure E) ∂μ)
      atTop (𝓝 (∫⁻ w, ∫⁻ z, f (J (P' w) z) ∂(R' w : Measure E) ∂μ)) := by
  classical
  intro E Q' R' J hinactive hgood test
  have hmJ : Measurable (fun z : StoppedRestartParent × E => J z.1 z.2) :=
    (measurable_joinedRestartPath θ D).comp
      (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))
  let F (n : ℕ) (w : W) (z : E) := if w ∈ A n then f (J (P n w) z) else f (X n w)
  let G (w : W) (z : E) := f (J (P' w) z)
  have hF (n : ℕ) : Measurable (fun z : W × E => F n z.1 z.2) :=
    (hf.measurable.comp (hmJ.comp (((hP n).comp measurable_fst).prodMk measurable_snd))).ite
      (measurable_fst (hA n)) (hf.measurable.comp ((hX n).comp measurable_fst))
  have hG (w : W) : Measurable (G w) :=
    hf.measurable.comp (hmJ.comp (measurable_const.prodMk measurable_id))
  have hm (n : ℕ) : Measurable (fun w => ∫⁻ z, F n w z ∂(Q' n w : Measure E)) := by
    let obs (w : W × (ℕ × ℕ × ℕ)) :=
      ∫⁻ z, F n w.1 z ∂(((Q w.2.1 w.2.2.2).prod (Q w.2.2.1 w.2.2.2)) : Measure E)
    have hObs : Measurable obs := by
      apply measurable_from_prod_countable_left
      intro v
      exact Measurable.lintegral_prod_right' (ν := (((Q v.1 v.2.2).prod (Q v.2.1 v.2.2)) : Measure E))
        (hF n)
    exact hObs.comp
      (measurable_id.prodMk ((hp false n).prodMk ((hp true n).prodMk (hk n))))
  apply tendsto_lintegral_conditional_join_or_test_limit
    (fun n _ => (hF n).comp (measurable_const.prodMk measurable_id)) hG hm hC
    (fun n w z => by
      change (if w ∈ A n then _ else _) ≤ C
      split <;> apply hbound)
  filter_upwards [hPlim, hinactive, hgood] with w hw hi hg
  cases hflag : (P' w).1 with
  | false =>
    right
    let v : E := ((⟨fun _ => 0, IsCadlag.const⟩, ()), (⟨fun _ => 0, IsCadlag.const⟩, ()))
    have he (a : StoppedRestartParent) (ha : a.1 = false) (z : E) : J a z = J a v := by
      apply CadlagPath.ext
      intro t
      funext i
      change joinedRestartReadout θ D _ t i = joinedRestartReadout θ D _ t i
      unfold joinedRestartReadout
      cases h : cutoffAddresses_succ_equiv D i with
      | none => rfl
      | some x => simp only [ha, Bool.false_eq_true, ite_false]
    obtain ⟨hnflag, hXlim⟩ := hi hflag
    rw [show (∫⁻ z, G w z ∂(R' w : Measure E)) = G w v by
      simp only [G, he _ hflag, lintegral_const, measure_univ, mul_one]]
    have H := hf.continuousAt.tendsto.comp hXlim
    apply H.congr'
    filter_upwards [hnflag] with n hn
    change f (X n w) = ∫⁻ z, F n w z ∂(Q' n w : Measure E)
    simp only [F, hn, ite_false, lintegral_const, measure_univ, mul_one]
  | true =>
    left
    obtain ⟨hPconv, hgate⟩ := hw hflag
    obtain ⟨hb, ha, hx, ⟨b, hb', hq, hstop, hp', hs'⟩, hsep⟩ := hg hflag
    have H (i : Bool) := hQ _ _ (hb i).1 (hb i).2.1 (hb i).2.2
    refine ⟨ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((H false).prodMk_nhds (H true)), ?_⟩
    filter_upwards [hsep] with z hz u hu
    have hU := (continuous_fst.fst.prodMk continuous_snd.fst).continuousAt.tendsto.comp hu
    have H' := hf.continuousAt.tendsto.comp
      (tendsto_joinedRestartPath_of_split θ D (hPconv.prodMk_nhds hU) hflag ha hx hb'
        hq hstop hp' hs' hz)
    apply H'.congr'
    filter_upwards [hgate] with n hn
    change f (J (P n w) (u n)) = F n w (u n)
    simp only [F, hn, ite_true]

end GrowthFragmentationMartingales.T68R
