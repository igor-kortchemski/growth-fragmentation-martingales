/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21

/-- Two independent paths have no common positive discontinuity when
one path's listed dates have atomless positive marginals. The
enumerations may include zero as a dummy date. -/
theorem ae_prod_no_common_discontinuity_of_date_cover
    {W V I J : Type*} [MeasurableSpace W] [MeasurableSpace V]
    [Countable I] [Countable J]
    {μ : Measure W} {ν : Measure V} [SFinite μ] [SFinite ν]
    {F : W → Path} {G : V → Path}
    {L : I → W → ℝ≥0} {R : J → V → ℝ≥0}
    (hL : ∀ i, Measurable (L i)) (hR : ∀ j, Measurable (R j))
    (hNA : ∀ j s, 0 < s → ν {v | R j v = s} = 0)
    (hF : ∀ᵐ w ∂μ, ∀ s > 0, ¬ ContinuousAt (F w) s → ∃ i, L i w = s)
    (hG : ∀ᵐ v ∂ν, ∀ s > 0, ¬ ContinuousAt (G v) s → ∃ j, R j v = s) :
    ∀ᵐ p ∂μ.prod ν, ∀ s > 0, ContinuousAt (F p.1) s ∨ ContinuousAt (G p.2) s := by
  have H (i : I) (j : J) : ∀ᵐ p ∂μ.prod ν, 0 < L i p.1 → R j p.2 ≠ L i p.1 := by
    have hm : MeasurableSet {p : W × V | 0 < L i p.1 → R j p.2 ≠ L i p.1} := by
      rw [show {p : W × V | 0 < L i p.1 → R j p.2 ≠ L i p.1} =
          {p : W × V | 0 < L i p.1}ᶜ ∪ {p : W × V | R j p.2 = L i p.1}ᶜ by
        ext p; exact imp_iff_not_or]

      exact (measurableSet_lt measurable_const ((hL i).comp measurable_fst)).compl.union
        (measurableSet_eq_fun ((hR j).comp measurable_snd) ((hL i).comp measurable_fst)).compl
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact ae_of_all _ fun w => by
      by_cases hw : 0 < L i w
      · have h : ∀ᵐ v ∂ν, R j v ≠ L i w := ae_iff.mpr (by simpa only [not_not] using hNA j _ hw)
        exact h.mono fun _ hv _ => hv
      · exact ae_of_all _ fun _ h => (hw h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (H i),
    (Measure.quasiMeasurePreserving_fst (ν := ν)).ae hF,
    (Measure.quasiMeasurePreserving_snd (μ := μ)).ae hG] with w hw hf hg
  intro s hs
  by_contra! h
  obtain ⟨i, hi⟩ := hf s hs h.1
  obtain ⟨j, hj⟩ := hg s hs h.2
  exact hw i j (hi ▸ hs) (hj.trans hi.symm)

private theorem drop_fromBirthPath_of_continuousAt
    {E : Type*} [Zero E] {G : ℝ≥0 → E} {s t : ℝ≥0} {f : E → ℝ}
    (ht : s < t) (h : ContinuousAt (fun a => f (G a)) (t - s)) :
    drop (fun r => f (fromBirthPath s G r)) t = 0 := by
  have hc : Continuous (fun r : ℝ≥0 => r - s) := continuous_id.sub continuous_const
  have hh : ContinuousAt (fun r => f (G (r - s))) t :=
    h.comp (f := fun r : ℝ≥0 => r - s) hc.continuousAt
  have he : (fun r => f (fromBirthPath s G r)) =ᶠ[𝓝 t] fun r => f (G (r - s)) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hsr : s ≤ r := le_of_lt (show s < r from hr)
    rw [fromBirthPath, ite_eq_left hsr]
  have H := hh.congr he.symm
  exact sub_eq_zero.mpr H.continuousWithinAt.leftLim_eq

/-- Physical continuity at positive ages transfers to the joined clocks. -/
theorem drops_disjoint_of_continuous_physical_restarts
    (θ : ℝ) (D : ℕ) {speed : ℝ≥0} (hspeed : 0 < speed)
    (P : StoppedRestartParent) (A : Bool → DrivingArray) (b : ℝ)
    (hm : ∀ i, 0 < P.2.2.1 i)
    (hg : ∀ i, RawUnitGood (1 - θ) (b / P.2.2.1 i) (A i))
    (hsep : ∀ s : ℝ≥0, 0 < s → ∀ u v : List Bool,
      ContinuousAt (fun t => cellBinaryReadout (1 - θ) (P.2.2.1 false) b
        (fun j => (A false j).1.1) (fun j => (A false j).2) t u) s ∨
      ContinuousAt (fun t => cellBinaryReadout (1 - θ) (P.2.2.1 true) b
        (fun j => (A true j).1.1) (fun j => (A true j).2) t v) s) :
    let d : RestartJoinData D := (P,
      movingUnitTreePath (1 - θ) speed D (A false, b / P.2.2.1 false),
      movingUnitTreePath (1 - θ) speed D (A true, b / P.2.2.1 true))
    ∀ (i j : cutoffAddresses D) t, P.2.1 < t →
      drop (fun r => fromBirthPath P.2.1 (restartAgePath θ D d false) r i) t = 0 ∨
      drop (fun r => fromBirthPath P.2.1 (restartAgePath θ D d true) r j) t = 0 := by
  intro d i j t ht
  have he (bit : Bool) (a : cutoffAddresses D) :
      (fun r => restartAgePath θ D d bit r a) = (fun r =>
        cellBinaryReadout (1 - θ) (P.2.2.1 bit) b (fun u => (A bit u).1.1)
          (fun u => (A bit u).2) (speed * r) a.val) := by
    funext r
    have H := cellBinaryReadout_scale (1 - θ) 1 b (hm bit) (fun u => (A bit u).1.1)
      (fun u => (A bit u).2) (speed * r)
      (finite_retainedBirths ((hg bit).2.subset fun _ ⟨s, _, hlt⟩ => ⟨s, hlt⟩)) a.val
    rw [mul_one, mul_left_comm ((P.2.2.1 bit ^ (1 - θ)).toNNReal) speed r] at H
    cases bit <;>
      simpa only [d, restartAgePath, Bool.false_eq_true, ite_false, ite_true, Pi.smul_apply, smul_eq_mul,
        movingUnitTreePath, dite_eq_left (hg false), dite_eq_left (hg true), regularUnitTreePath,
        CadlagPath.coe_mk] using H.symm
  have hc : Continuous (fun r => speed * r) := continuous_const.mul continuous_id
  rcases hsep (speed * (t - P.2.1)) (mul_pos hspeed (tsub_pos_of_lt ht)) i.val j.val with h | h
  · left
    apply drop_fromBirthPath_of_continuousAt (G := restartAgePath θ D d false) (f := fun z => z i) ht
    rw [he false i]
    exact h.comp hc.continuousAt
  · right
    apply drop_fromBirthPath_of_continuousAt (G := restartAgePath θ D d true) (f := fun z => z j) ht
    rw [he true j]
    exact h.comp hc.continuousAt

/-- The noncollision event is Borel. A countable cover of the first
path's nonzero jumps reduces the test to evaluations at stopping
dates. -/
theorem measurableSet_no_common_drop
    {W : Type*} [MeasurableSpace W] {F G : W → CadlagPath ℝ}
    (hF : Measurable F) (hG : Measurable G) (s : ℝ≥0) :
    MeasurableSet {w | ∀ t > s, drop (F w) t = 0 ∨ drop (G w) t = 0} := by
  let A (w : W) : BGW.Skorokhod.DLoc := ⟨F w, (F w).isCadlag⟩
  have hA : Measurable A := measurable_dloc_of_eval fun t => (CadlagPath.measurable_eval t).comp hF
  let T (n : ℕ) (w : W) := (BGW.Skorokhod.localJumpTimeCover n (A w)).untopD 0
  have hT (n : ℕ) : Measurable (T n) :=
    ((BGW.Skorokhod.localJumpTimeCover_spec.1 n).comp hA).untopD 0
  have hD {f : W → CadlagPath ℝ} (hf : Measurable f) (n : ℕ) :
      Measurable (fun w => drop (f w) (T n w)) := by
    have H := BGW.StableTrees.measurable_leftLim_of_cadlag
      (CadlagPath.measurable_eval₂ (E := ℝ)) (fun f : CadlagPath ℝ => f.isCadlag)
    exact (H.comp (hf.prodMk (hT n))).sub (CadlagPath.measurable_eval₂.comp (hf.prodMk (hT n)))
  have he : {w | ∀ t > s, drop (F w) t = 0 ∨ drop (G w) t = 0} =
      ⋂ n : ℕ, {w | T n w ≤ s ∨ drop (F w) (T n w) = 0 ∨ drop (G w) (T n w) = 0} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n
      exact (le_or_gt (T n w) s).imp_right (h _)
    · intro h t ht
      by_cases hz : drop (F w) t = 0
      · exact Or.inl hz
      have hj : (A w).1 t ≠ Function.leftLim (A w).1 t := fun he => hz (sub_eq_zero.mpr he.symm)
      obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 (A w) t (zero_le.trans_lt ht) hj
      have ht' : T n w = t := by simp only [T, hn, WithTop.untopD_coe]
      exact (ht' ▸ h n).resolve_left ht.not_ge
  rw [he]
  exact MeasurableSet.iInter fun n => (measurableSet_le (hT n) measurable_const).union
    ((measurableSet_eq_fun (hD hF n) measurable_const).union
      (measurableSet_eq_fun (hD hG n) measurable_const))

/-- The separation test used by the successor is Borel in the pair
of conditional path observations at a fixed active parent. -/
theorem measurableSet_restartJoin_no_common_drop (θ : ℝ) (D : ℕ)
    (P : StoppedRestartParent) (hP : P.1 = true) :
    MeasurableSet {z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                      (CadlagPath (cutoffAddresses D → ℝ) × Unit) |
      ∀ (i j : cutoffAddresses D) t, P.2.1 < t →
        drop (fun r => fromBirthPath P.2.1 (restartAgePath θ D (P, z.1.1, z.2.1) false) r i) t = 0 ∨
        drop (fun r => fromBirthPath P.2.1 (restartAgePath θ D (P, z.1.1, z.2.1) true) r j) t = 0} := by
  let R (i : Bool) (a : cutoffAddresses D)
      (z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
        (CadlagPath (cutoffAddresses D → ℝ) × Unit)) : CadlagPath ℝ :=
    ⟨fun t => joinedRestartPath θ D (P, z.1.1, z.2.1) t
      ((cutoffAddresses_succ_equiv D).symm (some (i, a))),
      (joinedRestartPath θ D (P, z.1.1, z.2.1)).isCadlag.continuous_comp (continuous_apply _)⟩
  have hR (i : Bool) (a : cutoffAddresses D) : Measurable (R i a) := by
    apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
    apply Measurable.of_eval
    intro r
    change Measurable (fun z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
      (CadlagPath (cutoffAddresses D → ℝ) × Unit) => joinedRestartPath θ D (P, z.1.1, z.2.1) (Real.toNNReal r)
      ((cutoffAddresses_succ_equiv D).symm (some (i, a))))
    exact (measurable_pi_apply _).comp ((CadlagPath.measurable_eval (Real.toNNReal r)).comp
      ((measurable_joinedRestartPath θ D).comp
        ((measurable_const (a := P)).prodMk (measurable_fst.fst.prodMk measurable_snd.fst))))
  have he (i : Bool) (a : cutoffAddresses D) (z) :
      ⇑(R i a z) = fun t =>
        fromBirthPath P.2.1 (restartAgePath θ D (P, z.1.1, z.2.1) i) t a := by
    funext t
    simp only [R, CadlagPath.coe_mk, joinedRestartPath]
    simp only [joinedRestartReadout, Equiv.apply_symm_apply, hP, ite_true]
  simp_rw [← he]
  rw [show {z | ∀ i j t, P.2.1 < t → drop (R false i z) t = 0 ∨ drop (R true j z) t = 0} =
      ⋂ i, ⋂ j, {z | ∀ t > P.2.1, drop (R false i z) t = 0 ∨ drop (R true j z) t = 0} by
    ext z; simp]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_no_common_drop (hR false i) (hR true j) P.2.1

end GrowthFragmentationMartingales.T68R
