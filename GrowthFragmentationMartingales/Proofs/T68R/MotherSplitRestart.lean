/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T42.WeightedPopulation
public import GrowthFragmentationMartingales.Proofs.T42.OriginalSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RestartScaling
public import GrowthFragmentationMartingales.Proofs.T68R.GoodCutoffs

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open N21 N6

/-- The mass loss at a jump of the live raw driver. -/
@[expose] noncomputable def rawMassDrop (x : ℝ) (f : Path) (s : ℝ≥0) : ℝ :=
  x * (Real.exp (Function.leftLim f s) - Real.exp (f s))

/-- The first qualifying raw split, including a strict survival margin
for the mother up to the split. This test uses only the stopped history. -/
@[expose] def FirstRetainedRawSplit (x b : ℝ) (s : ℝ≥0) (f : Path) : Prop :=
  b < rawMassDrop x f s ∧ (∃ η > 0, ∀ t ≤ s, b + η ≤ x * Real.exp (f t)) ∧
    ∀ t < s, rawMassDrop x f t ≤ b

theorem measurableSet_firstRetainedRawSplit (x : ℝ) {b : ℝ} (hb : 0 < b) :
    MeasurableSet {w : ℝ≥0 × DLoc | FirstRetainedRawSplit x b w.1 w.2.1} := by
  let j (k : ℕ) (g : DLoc) := (localJumpTimeCover k g).untopD 0
  have hj (k : ℕ) : Measurable (j k) := (localJumpTimeCover_spec.1 k).untopD 0
  have hdrop : Measurable (fun z : DLoc × ℝ≥0 => rawMassDrop x z.1.1 z.2) :=
    measurable_const.mul ((Real.measurable_exp.comp
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun g => g.2)).sub
        (Real.measurable_exp.comp DLoc.measurable_eval₂))
  let J := ⋂ k : ℕ, {w : ℝ≥0 × DLoc | ¬ j k w.2 < w.1 ∨ rawMassDrop x w.2.1 (j k w.2) ≤ b}
  have hJ : MeasurableSet J := MeasurableSet.iInter fun k =>
    (measurableSet_lt ((hj k).comp measurable_snd) measurable_fst).compl.union
      (measurableSet_le (hdrop.comp (measurable_snd.prodMk ((hj k).comp measurable_snd))) measurable_const)
  have he (w : ℝ≥0 × DLoc) : w ∈ J ↔ ∀ t < w.1, rawMassDrop x w.2.1 t ≤ b := by
    constructor
    · intro hw t ht
      by_cases hd : w.2.1 t = Function.leftLim w.2.1 t
      · simp [rawMassDrop, hd, hb.le]
      · have ht0 : 0 < t := by
          by_contra! h
          have ht0 : t = 0 := le_antisymm h bot_le
          rw [ht0] at hd
          exact hd (leftLim_eq_of_isBot isBot_zero).symm
        obtain ⟨k, hk⟩ := localJumpTimeCover_spec.2 w.2 t ht0 hd
        have hkt : j k w.2 = t := by simp only [j, hk, WithTop.untopD_coe]
        have H := mem_iInter.mp hw k
        change ¬ j k w.2 < w.1 ∨ rawMassDrop x w.2.1 (j k w.2) ≤ b at H
        rw [hkt] at H
        exact H.resolve_left (not_not_intro ht)
    · intro hw
      exact mem_iInter.mpr fun k => or_iff_not_imp_left.mpr fun h => hw _ (not_not.mp h)
  let S := {w : ℝ≥0 × DLoc | ∃ η > 0, ∀ t ≤ w.1, b + η ≤ x * Real.exp (w.2.1 t)}
  have hS : MeasurableSet S :=
    measurableSet_has_prefix_margin measurable_fst
      (measurable_const.mul (Real.measurable_exp.comp (DLoc.measurable_eval₂.comp
        (measurable_fst.snd.prodMk measurable_snd))))
      (fun w => fun t =>
        (continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt (w.2.2.isRightContinuous t)))) b
  have hA := measurableSet_lt (measurable_const (a := b)) (hdrop.comp (measurable_snd.prodMk measurable_fst))
  convert hA.inter (hS.inter hJ) using 1
  ext w
  exact and_congr_right fun _ => and_congr_right fun _ => (he w).symm

/-- The continuing mother's residual driver is fresh even after testing
that the selected live jump is the first retained split on its stopped
history. -/
theorem map_firstRetainedRawSplit_jumpRestart {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (n : ℕ) (x : ℝ) {b : ℝ} (hb : 0 < b) :
    let d (w : Ω) : N6.KilledDriver := (N4.driverPath hξ w, ζ w)
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    (μ.restrict E).map (fun w => (H w, jumpRestart (e n) (d w))) =
      ((μ.restrict E).map H).prod (μ.map d) := by
  intro d H E
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let A := {w | firstLiveJump e n (d w)}
  let B := {w : ℝ≥0 × DLoc | FirstRetainedRawSplit x b w.1 w.2.1}
  let R (w : Ω) := jumpRestart (e n) (d w)
  have hB : MeasurableSet B := measurableSet_firstRetainedRawSplit x hb
  have hD : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hD.fst
  have hR : Measurable R := (measurable_jumpRestart _).comp hD
  let : IsFiniteMeasure ((μ.restrict A).map H) := Measure.isFiniteMeasure_map _ _
  have hmap := map_killedHistory_jumpRestart_first hξ e n
  change (μ.restrict A).map (fun w => (H w, R w)) = ((μ.restrict A).map H).prod (μ.map d) at hmap
  have he : E = H ⁻¹' B ∩ A := by ext w; exact and_comm
  rw [he, ← Measure.restrict_restrict (hH hB), ← Measure.restrict_map hH hB,
    Measure.restrict_prod_eq_prod_univ]
  rw [← hmap, Measure.restrict_map (hH.prodMk hR) (hB.prod MeasurableSet.univ)]
  congr 2
  ext w
  simp [B]

/-- The raw mass loss equals the physical loss at a live event time. -/
theorem rawMassDrop_eq_drop_eventTime {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ) :
    rawMassDrop x y s = drop (cellProcess α x y ζ) (N5.eventTime α x y s) := by
  by_cases h0 : s = 0
  · subst s
    simp [rawMassDrop, drop, N5.eventTime_zero, leftLim_eq_of_isBot isBot_zero]
  · rw [drop, N5.cellProcess_eventTime hy hx hs,
      N5.leftLim_cellProcess_eventTime hy hx (pos_of_ne_zero h0) hs, rawMassDrop, mul_sub]

/-- At the first retained physical split, the raw driver satisfies the
stopped-history selection test. -/
theorem firstRetainedRawSplit_of_first_watch {α x b : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hg : IsCadlag (cellProcess α x y ζ))
    (hreg : RegularWatchCutoff b (cellProcess α x y ζ))
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ)
    (h : WatchRetainedSplit b b (cellProcess α x y ζ) (N5.eventTime α x y s))
    (hfirst : ∀ t < N5.eventTime α x y s, ¬ WatchRetainedSplit b b (cellProcess α x y ζ) t) :
    FirstRetainedRawSplit x b s y := by
  have hm := N5.eventTime_strictMono (α := α) hy hx
  have hp := prefix_gap_of_not_mem_rationalPrefixInfima hg hreg.1 (h.2 _ le_rfl).ne'
  obtain ⟨η, hη, hsurvive⟩ := hp.resolve_right fun ⟨t, ht, hlow⟩ => (h.2 t ht).asymm hlow
  refine ⟨(rawMassDrop_eq_drop_eventTime hy hx hs).symm ▸ h.1, ⟨η, hη, ?_⟩, ?_⟩
  · intro t ht
    rw [← N5.cellProcess_eventTime hy hx ((ENNReal.coe_le_coe.mpr ht).trans_lt hs)]
    exact hsurvive _ (hm.monotone ht)
  · intro t ht
    rw [rawMassDrop_eq_drop_eventTime hy hx ((ENNReal.coe_le_coe.mpr ht.le).trans_lt hs)]
    exact le_of_not_gt fun hd => hfirst _ (hm ht) ⟨hd, fun r hr => h.2 r (hr.trans (hm ht).le)⟩

/-- The raw test at a live jump selects the first retained physical
split. Positivity on the prefix is preserved by the Lamperti clock. -/
theorem first_watch_of_firstRetainedRawSplit {α x b : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hb : 0 < b) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ)
    (h : FirstRetainedRawSplit x b s y) :
    let t := N5.eventTime α x y s
    WatchRetainedSplit b b (cellProcess α x y ζ) t ∧
      ∀ r < t, ¬ WatchRetainedSplit b b (cellProcess α x y ζ) r := by
  intro t
  have hm := N5.eventTime_strictMono (α := α) hy hx
  have hlt : (((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞)) < lampertiTotal α y ζ := by
    change (((N5.clockScale α x * N5.eventTime α x y s : ℝ≥0) : ℝ≥0∞)) < _
    rw [N5.clockScale_eventTime hy hx, N5.clock_lt_lampertiTotal_iff hy]
    exact hs
  obtain ⟨η, hη, hsurvive⟩ := h.2.1
  refine ⟨⟨(rawMassDrop_eq_drop_eventTime hy hx hs) ▸ h.1, ?_⟩, ?_⟩
  · intro r hr
    have hr' : (((N5.clockScale α x * r : ℝ≥0) : ℝ≥0∞)) < lampertiTotal α y ζ :=
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hr bot_le)).trans_lt hlt
    let u := LampertiPath.inverseClock (-α) y (N5.clockScale α x * r)
    have he : N5.eventTime α x y u = r := N5.eventTime_inverseClock hy hx hr'
    have hu : u ≤ s := (hm.le_iff_le).mp (he ▸ hr)
    rw [← he, N5.cellProcess_eventTime hy hx ((ENNReal.coe_le_coe.mpr hu).trans_lt hs)]
    exact (lt_add_of_pos_right _ hη).trans_le (hsurvive u hu)
  · intro r hr H
    have hz : 0 < r := by
      by_contra! hnr
      have hzero : r = 0 := le_antisymm hnr bot_le
      have hd := H.1
      rw [hzero, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hd
      exact hb.not_gt hd
    have hj : 0 < negJump (cellProcess α x y ζ) r := by
      have H' := H.1
      rw [drop] at H'
      rw [negJump, ite_eq_left ⟨hb.trans (H.2 _ le_rfl), sub_pos.mp (hb.trans H')⟩]
      exact hb.trans H'
    obtain ⟨u, _, hu, _, he⟩ := N5.exists_eventTime_of_negJump_pos hy hx hz hj
    have hus : u < s := hm.lt_iff_lt.mp (he ▸ hr)
    have Hd := H.1
    rw [← he, ← rawMassDrop_eq_drop_eventTime hy hx hu] at Hd
    exact (h.2.2 u hus).not_gt Hd

/-- Selection of the mother's raw split is preserved by using the
stopped driver through the jump. -/
theorem firstRetainedRawSplit_driverPrefix_iff (x b : ℝ) (s : ℝ≥0) (f : DLoc) :
    FirstRetainedRawSplit x b s (N5.driverPrefix s f).1 ↔ FirstRetainedRawSplit x b s f.1 := by
  let g := N5.driverPrefix s f
  have he (t : ℝ≥0) (ht : t ≤ s) : g.1 t = f.1 t := by
    change f.1 (min t s) = f.1 t
    rw [min_eq_left ht]
  have hl (t : ℝ≥0) (ht : t ≤ s) : Function.leftLim g.1 t = Function.leftLim f.1 t := by
    by_cases h0 : t = 0
    · simp [h0, leftLim_eq_of_isBot isBot_zero, he 0 bot_le]
    · let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h0⟩
      apply leftLim_eq_of_tendsto
      refine (f.2.tendsto_nhdsLT_leftLim t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (he u ((mem_Iio.mp hu).le.trans ht)).symm
  have hd (t : ℝ≥0) (ht : t ≤ s) : rawMassDrop x g.1 t = rawMassDrop x f.1 t := by
    rw [rawMassDrop, rawMassDrop, hl t ht, he t ht]
  change FirstRetainedRawSplit x b s g.1 ↔ _
  unfold FirstRetainedRawSplit
  exact and_congr (by rw [hd s le_rfl]) (and_congr
    (exists_congr fun η => and_congr_right fun _ =>
      forall_congr' fun t => forall_congr' fun ht : t ≤ s => by rw [he t ht])
    (forall_congr' fun t => forall_congr' fun ht : t < s => by rw [hd t ht.le]))

/-- The raw test selects at most one time, before choosing a code
for that jump. -/
theorem firstRetainedRawSplit_unique {x b : ℝ} {f : Path} {s t : ℝ≥0}
    (hs : FirstRetainedRawSplit x b s f) (ht : FirstRetainedRawSplit x b t f) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact (hs.1.not_ge (ht.2.2 s h)).elim
  · exact h
  · exact (ht.1.not_ge (hs.2.2 t h)).elim

/-- A first retained physical split has a live code in the raw
stopping family. The code selects exactly the event used in the
continuing-mother restart law. -/
theorem exists_rawCode_of_firstRetainedSplit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (w : Ω) {α x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    {t : ℝ≥0} (ht : 0 < t)
    (hg : IsCadlag (cellProcess α x (ξ w) (ζ w)))
    (hreg : RegularWatchCutoff b (cellProcess α x (ξ w) (ζ w)))
    (hs : WatchRetainedSplit b b (cellProcess α x (ξ w) (ζ w)) t)
    (hfirst : ∀ r < t, ¬ WatchRetainedSplit b b (cellProcess α x (ξ w) (ζ w)) r) :
    ∃ n,
      let H := jumpCutHistory (e n) (N4.driverPath hξ w)
      firstLiveJump e n (N4.driverPath hξ w, ζ w) ∧ FirstRetainedRawSplit x b H.1 H.2.1 ∧
        N5.eventTime α x (ξ w) H.1 = t := by
  have hj : 0 < negJump (cellProcess α x (ξ w) (ζ w)) t := by
    have H := hs.1
    rw [drop] at H
    rw [negJump, ite_eq_left ⟨hb.trans (hs.2 _ le_rfl),
      sub_pos.mp (hb.trans H)⟩]
    exact hb.trans H
  obtain ⟨s, hs0, hsl, hsign, htime⟩ := N5.exists_eventTime_of_negJump_pos (hξ.cadlag w) hx ht hj
  have hne : ξ w s ≠ Function.leftLim (ξ w) s := by
    intro h
    simp [Xi.signedJump, h] at hsign
  obtain ⟨i, hi⟩ := exists_jumpCut_eq (hξ.cadlag w) hs0 hne
  obtain ⟨j, rfl⟩ := he i
  let hex : ∃ n, jumpCut (e n) (ξ w) = (s : ℝ≥0∞) := ⟨j, hi⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  have hnfirst (j : Fin n) : jumpCut (e j) (ξ w) ≠ jumpCut (e n) (ξ w) :=
    fun h => Nat.find_min hex j.isLt (h.trans hn)
  have H := firstRetainedRawSplit_of_first_watch (hξ.cadlag w) hx hg hreg hsl (htime.symm ▸ hs)
    (fun r hr => hfirst r (htime ▸ hr))
  refine ⟨n, ⟨hnfirst, hn.symm ▸ hsl⟩, ?_, ?_⟩
  · change FirstRetainedRawSplit x b
      (jumpCut (e n) (ξ w)).toNNReal (N5.driverPrefix (jumpCut (e n) (ξ w)).toNNReal (N4.driverPath hξ w)).1
    rw [hn, ENNReal.toNNReal_coe]
    exact (firstRetainedRawSplit_driverPrefix_iff x b s (N4.driverPath hξ w)).mpr H
  · change N5.eventTime α x (ξ w) (jumpCut (e n) (ξ w)).toNNReal = t
    rw [hn, ENNReal.toNNReal_coe]
    exact htime

/-- On a first retained split history, the continuing mother and
selected daughter have independent fresh driving arrays for tests
that depend only on active rows. The prefix test is imposed before
taking the product law. -/
theorem lintegral_firstRetainedRawSplit_switchTrees {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : N6.DrivingArray)
    {α x q b : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : (ℝ≥0 × DLoc) × (N6.DrivingArray × N6.DrivingArray × (ℕ → N6.DrivingArray)) → ℝ≥0∞}
    (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : N6.KilledDriver) (D D' : SwitchSlot → N6.DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) → F (H, switchTrees R D) = F (H, switchTrees R D')) :
    let d (w : Ω) := N6.drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let _U := {w | firstLiveJump e n (d w)}
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    let M := μ.map (N6.drivingArray hξ)
    (∫⁻ w in E, F (H w, originalSwitchTrees α hx D₀ (e n) (d w)
      (fun j u => N6.drivingArray hξ w (u ++ [j]))) ∂μ) =
      ∫⁻ p, F p ∂(((μ.restrict E).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) := by
  intro d H U E M
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let B := {w : ℝ≥0 × DLoc | FirstRetainedRawSplit x b w.1 w.2.1}
  let G := {p : (ℝ≥0 × DLoc) × (N6.DrivingArray × N6.DrivingArray × (ℕ → N6.DrivingArray)) | p.1 ∈ B}.indicator F
  have hB := measurableSet_firstRetainedRawSplit x hb
  have hG : Measurable G := hF.indicator (measurable_fst hB)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp
    ((measurable_pi_apply []).comp (N6.measurable_drivingArray hξ)).fst
  have ht := lintegral_liveSwitchTrees (α := α) hξ D₀ hx hq hneg e n hG (fun H R D D' h => by
    change (B.indicator (fun H => F (H, switchTrees R D)) H) =
      (B.indicator (fun H => F (H, switchTrees R D')) H)
    by_cases hH : H ∈ B
    · simp only [indicator_of_mem hH, hrows H R D D' h]
    · simp only [indicator_of_notMem hH])
  have hs := lintegral_rootRows_firstLiveJump hξ e n
    (F := fun p => G (jumpCutHistory (e n) p.1.1, originalSwitchTrees α hx D₀ (e n) p.1 p.2))
    (hG.comp (((measurable_jumpCutHistory (e n)).comp measurable_fst.fst).prodMk
      (measurable_originalSwitchTrees α hx D₀ (e n))))
  have h := hs.trans ht
  change (∫⁻ w in U, G (H w, originalSwitchTrees α hx D₀ (e n) (d w)
    (fun j u => N6.drivingArray hξ w (u ++ [j]))) ∂μ) = _ at h
  have he : E = H ⁻¹' B ∩ U := by ext w; exact and_comm
  change _ = ∫⁻ p, G p ∂(((μ.restrict U).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) at h
  have hG' : G = (B ×ˢ univ).indicator F := by
    funext p
    have hp : p ∈ {p | p.1 ∈ B} ↔ p ∈ B ×ˢ (univ : Set _) := by simp
    by_cases h : p ∈ B ×ˢ (univ : Set _)
    · exact (indicator_of_mem (hp.mpr h) F).trans (indicator_of_mem h F).symm
    · exact (indicator_of_notMem (hp.not.mpr h) F).trans (indicator_of_notMem h F).symm
  have hleft : (fun w => G (H w, originalSwitchTrees α hx D₀ (e n) (d w)
      (fun j u => N6.drivingArray hξ w (u ++ [j])))) =
      (H ⁻¹' B).indicator (fun w => F (H w, originalSwitchTrees α hx D₀ (e n) (d w)
        (fun j u => N6.drivingArray hξ w (u ++ [j])))) := by rfl
  rw [hleft, lintegral_indicator (hH hB), Measure.restrict_restrict (hH hB), ← he] at h
  rw [hG', lintegral_indicator (hB.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_map hH hB,
    Measure.restrict_restrict (hH hB), ← he] at h
  exact h

end GrowthFragmentationMartingales.T68R
