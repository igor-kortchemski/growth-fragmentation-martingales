/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21

/-- The selected code for a first retained raw split. -/
@[expose] def ordinaryRawSplitEvent (e : ℕ → JumpCutIndex) (x b : ℝ) (n : ℕ) :
    Set KilledDriver :=
  {d | firstLiveJump e n d ∧
    let H := jumpCutHistory (e n) d.1
    FirstRetainedRawSplit x b H.1 H.2.1}

theorem measurableSet_ordinaryRawSplitEvent (e : ℕ → JumpCutIndex) (x : ℝ)
    {b : ℝ} (hb : 0 < b) (n : ℕ) :
    MeasurableSet (ordinaryRawSplitEvent e x b n) :=
  (measurableSet_firstLiveJump e n).inter
    (((measurable_jumpCutHistory (e n)).comp measurable_fst) (measurableSet_firstRetainedRawSplit x hb))

theorem ordinaryRawSplitEvent_pairwiseDisjoint (e : ℕ → JumpCutIndex) (x b : ℝ) :
    Pairwise (fun i j => Disjoint (ordinaryRawSplitEvent e x b i) (ordinaryRawSplitEvent e x b j)) := by
  intro i j hij
  apply disjoint_left.2
  intro d hi hj
  let s (n : ℕ) := (jumpCut (e n) d.1.1).toNNReal
  have he (n : ℕ) (h : d ∈ ordinaryRawSplitEvent e x b n) :
      FirstRetainedRawSplit x b (s n) d.1.1 :=
    (firstRetainedRawSplit_driverPrefix_iff x b _ d.1).mp h.2
  have hs := firstRetainedRawSplit_unique (he i hi) (he j hj)
  have heq : jumpCut (e i) d.1.1 = jumpCut (e j) d.1.1 :=
    (ENNReal.coe_toNNReal (ne_top_of_lt hi.1.2)).symm.trans
      ((congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hs).trans (ENNReal.coe_toNNReal (ne_top_of_lt hj.1.2)))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.1.1 ⟨i, h⟩ heq
  · exact hi.1.1 ⟨j, h⟩ heq.symm

/-- The raw code identifies the split age in a cell with the original
clock, including its first occurrence among retained splits. -/
theorem ordinaryRawSplitEvent_first_watch {e : ℕ → JumpCutIndex} {α x b : ℝ}
    (hx : 0 < x) (hb : 0 < b) {n : ℕ} {d : KilledDriver}
    (h : d ∈ ordinaryRawSplitEvent e x b n) :
    let τ := switchAge α x (jumpCutHistory (e n) d.1)
    let g := motherPath α x d
    WatchRetainedSplit b b g τ ∧ ∀ t < τ, ¬ WatchRetainedSplit b b g t := by
  simp only [switchAge_jumpCutHistory]
  apply first_watch_of_firstRetainedRawSplit d.1.2 hx hb
  · rw [ENNReal.coe_toNNReal (ne_top_of_lt h.1.2)]
    exact h.1.2
  · exact (firstRetainedRawSplit_driverPrefix_iff x b _ d.1).mp h.2

/-- A measurable selector for the countable split partition, with
`none` on histories outside the partition. -/
@[expose] noncomputable def ordinaryRawSplitIndex
    (e : ℕ → JumpCutIndex) (x b : ℝ) (d : KilledDriver) : Option ℕ :=
  if h : ∃ n, d ∈ ordinaryRawSplitEvent e x b n then some (Nat.find h) else none

theorem ordinaryRawSplitIndex_eq_some_iff (e : ℕ → JumpCutIndex) (x b : ℝ)
    (d : KilledDriver) (n : ℕ) :
    ordinaryRawSplitIndex e x b d = some n ↔ d ∈ ordinaryRawSplitEvent e x b n := by
  unfold ordinaryRawSplitIndex
  split
  · rename_i h
    rw [Option.some.injEq]
    refine ⟨fun he => he ▸ Nat.find_spec h, fun hn => ?_⟩
    by_contra hn'
    exact disjoint_left.mp (ordinaryRawSplitEvent_pairwiseDisjoint e x b hn') (Nat.find_spec h) hn
  · rename_i h
    exact ⟨fun he => by contradiction, fun hn => (h ⟨n, hn⟩).elim⟩

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : DiscreteMeasurableSpace (Option ℕ) := ⟨fun _ => trivial⟩

theorem measurable_ordinaryRawSplitIndex (e : ℕ → JumpCutIndex) (x : ℝ)
    {b : ℝ} (hb : 0 < b) :
    Measurable (ordinaryRawSplitIndex e x b) := by
  apply measurable_to_countable'
  intro a
  cases a with
  | none =>
    have H : ordinaryRawSplitIndex e x b ⁻¹' {none} =
        (⋃ n : ℕ, ordinaryRawSplitEvent e x b n)ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
      simp only [← ordinaryRawSplitIndex_eq_some_iff]
      cases ordinaryRawSplitIndex e x b w <;> simp
    rw [H]
    exact (MeasurableSet.iUnion (measurableSet_ordinaryRawSplitEvent e x hb)).compl
  | some n =>
    change MeasurableSet {w | ordinaryRawSplitIndex e x b w = some n}
    simp only [ordinaryRawSplitIndex_eq_some_iff]
    exact measurableSet_ordinaryRawSplitEvent e x hb n

/-- The selected code exists exactly when the physical root splits. -/
theorem ordinaryRawSplitIndex_eq_none_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (w : Ω) {α x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hg : IsCadlag (cellProcess α x (ξ w) (ζ w)))
    (hreg : RegularWatchCutoff b (cellProcess α x (ξ w) (ζ w))) :
    ordinaryRawSplitIndex e x b (N4.driverPath hξ w, ζ w) = none ↔
      ∀ t, ¬ WatchRetainedSplit b b (cellProcess α x (ξ w) (ζ w)) t := by
  constructor
  · intro hn t ht
    obtain ⟨s, hs, hfirst⟩ := exists_first_watchRetainedSplit hg hb ht
    have hs0 : 0 < s := by
      by_contra! h
      have hd := hs.1
      rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hd
      exact hb.not_gt hd
    obtain ⟨n, hl, hr, _⟩ := exists_rawCode_of_firstRetainedSplit hξ e he w hx hb hs0 hg hreg hs hfirst
    have H := (ordinaryRawSplitIndex_eq_some_iff e x b _ n).mpr ⟨hl, hr⟩
    rw [hn] at H
    contradiction
  · intro hn
    cases h : ordinaryRawSplitIndex e x b (N4.driverPath hξ w, ζ w) with
    | none => rfl
    | some n =>
      have hd := (ordinaryRawSplitIndex_eq_some_iff e x b _ n).mp h
      exact (hn _ (ordinaryRawSplitEvent_first_watch (α := α) hx hb hd).1).elim

/-- The limit parent is determined by the selected raw history. If
there is no split, its only populated coordinate is the stopped root. -/
@[expose] noncomputable def ordinaryCellParent (θ : ℝ) (speed : ℝ≥0)
    (e : ℕ → JumpCutIndex) {x : ℝ} (hx : 0 < x) (b : ℝ) (d : KilledDriver) :
    StoppedRestartParent :=
  match ordinaryRawSplitIndex e x b d with
  | some n => rawSplitParent (1 - θ) speed hx (jumpCutHistory (e n) d.1)
  | none => (false, 0, fun _ => 0, CadlagPath.ofFun fun t =>
      if ((speed * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b (motherPath (1 - θ) x d)
        then motherPath (1 - θ) x d (speed * t) else 0)

theorem ordinaryCellParent_some (θ : ℝ) (speed : ℝ≥0) (e : ℕ → JumpCutIndex)
    {x : ℝ} (hx : 0 < x) {b : ℝ} {d : KilledDriver} {n : ℕ}
    (h : d ∈ ordinaryRawSplitEvent e x b n) :
    ordinaryCellParent θ speed e hx b d = rawSplitParent (1 - θ) speed hx (jumpCutHistory (e n) d.1) := by
  unfold ordinaryCellParent
  rw [(ordinaryRawSplitIndex_eq_some_iff e x b d n).mpr h]

/-- At each positive cutoff the selected pieces and the inactive
complement partition integrals on the original cell space. -/
theorem lintegral_eq_inactive_add_tsum_rawSplitEvent
    {W : Type*} [MeasurableSpace W] (μ : Measure W) {d : W → KilledDriver} (hd : Measurable d)
    (e : ℕ → JumpCutIndex) (x : ℝ) {b : ℝ} (hb : 0 < b)
    (F : W → ℝ≥0∞) :
    (∫⁻ w, F w ∂μ) =
      (∫⁻ w in {w | ordinaryRawSplitIndex e x b (d w) = none}, F w ∂μ) +
        ∑' n, ∫⁻ w in d ⁻¹' ordinaryRawSplitEvent e x b n, F w ∂μ := by
  let E (n : ℕ) := d ⁻¹' ordinaryRawSplitEvent e x b n
  let A := ⋃ n, E n
  have hE (n : ℕ) : MeasurableSet (E n) := hd (measurableSet_ordinaryRawSplitEvent e x hb n)
  have hdis : Pairwise (fun i j => Disjoint (E i) (E j)) := fun i j hij =>
    (ordinaryRawSplitEvent_pairwiseDisjoint e x b hij).preimage d
  have ha : {w | ordinaryRawSplitIndex e x b (d w) = none} = Aᶜ := by
    ext w
    simp only [mem_ofPred_eq, A, E, mem_compl_iff, mem_iUnion, mem_preimage,
      ← ordinaryRawSplitIndex_eq_some_iff]
    cases ordinaryRawSplitIndex e x b (d w) <;> simp
  rw [ha, ← lintegral_iUnion hE hdis]
  exact ((lintegral_add_compl F (MeasurableSet.iUnion hE)).symm).trans (add_comm _ _)

/-- The inactive joined path has the chronological root readout and
all other coordinates equal to zero, regardless of the seed paths. -/
theorem ordinaryCellParent_eq_readout_when_inactive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (θ : ℝ) (D : ℕ) {speed : ℝ≥0} (_hv : 0 < speed)
    {b q : ℝ} (hb' : 0 < b) (hq0 : 0 ≤ q) (w : Ω) :
    let α := 1 - θ
    let d := drivingArray hξ w []
    let g (_ : Ω) := cell α 1 (ξ w) (ζ w) []
    let P := ordinaryCellParent θ speed e zero_lt_one b d
    ordinaryRawSplitIndex e 1 b d = none →
    jumpPowerSum (g w) q ⊤ ≠ ⊤ → IsCadlag (g w) → (∀ j : ℕ, 0 < ζ w [j]) →
    (∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) →
    RegularWatchCutoff b (g w) →
    ∀ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
        (CadlagPath (cutoffAddresses D → ℝ) × Unit),
    joinedRestartPath θ D (P, z.1.1, z.2.1) =
      CadlagPath.ofFun (fun t (a : cutoffAddresses (D + 1)) =>
        cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val) := by
  intro α d g P hn hpow hg hl hfin hreg z
  have hno := (ordinaryRawSplitIndex_eq_none_iff (hξ.isDriver []) e he w zero_lt_one hb' hg hreg).mp hn
  have hp : P.1 = false := by simp only [P, ordinaryCellParent, hn]
  have heq : ⇑(joinedRestartPath θ D (P, z.1.1, z.2.1)) =
      fun t (a : cutoffAddresses (D + 1)) => cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val := by
    funext t a
    obtain ⟨a, rfl⟩ := (cutoffAddresses_succ_equiv D).symm.surjective a
    change joinedRestartReadout θ D _ t _ = _
    cases a with
    | none =>
      simp only [joinedRestartReadout, Equiv.apply_symm_apply, cutoffAddresses_succ_equiv_symm_none_val]
      have hr := cellBinaryReadout_root_eq_watchRetainedStop hb' hq0 hpow hg
        (fun j => (hξ.isDriver [j]).cadlag w) (fun j => (hξ.isDriver [j]).zero w)
        hl (hfin (speed * t))
      have hc := CadlagPath.coe_ofFun (isCadlag_mul_time (isCadlag_eraseAt hg (watchRetainedStop b b (g w))) speed)
      simp only [P, ordinaryCellParent, hn]
      exact (congrFun hc t).trans hr.symm
    | some a =>
      obtain ⟨i, j⟩ := a
      simp only [joinedRestartReadout, Equiv.apply_symm_apply, hp, Bool.false_eq_true, ite_false,
        cutoffAddresses_succ_equiv_symm_some_val]
      exact (cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb' hq0 hpow
        (fun j => (hξ.isDriver [j]).cadlag w) (fun j => (hξ.isDriver [j]).zero w)
        hl (fun s _ => hno s) (List.cons_ne_nil _ _)).symm
  rw [← heq, CadlagPath.ofFun_coe]

/-- The selected-split identities combine into the full cell test.
The inactive complement contributes just the stopped root. -/
theorem lintegral_ordinaryCellParent_join
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {θ q : ℝ} (hq : c.IsRoot q) (hq0 : 0 ≤ q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) {b : ℝ≥0} (hb : 0 < b)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (D : ℕ)
    {speed : ℝ≥0} (hv : 0 < speed)
    (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let P (w : Ω) := ordinaryCellParent θ speed e zero_lt_one b (d w)
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let R := unitRestartObservationLaw θ speed D M
    (∀ᵐ w ∂μ, jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧
      (∀ j : ℕ, 0 < ζ w [j]) ∧ (∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) ∧
      RegularWatchCutoff b (g w)) →
    (∀ᵐ A ∂M, (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
      ∀ r > (0 : ℝ), {u : Ulam | ∃ t, r < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) →
    (∫⁻ w, f (CadlagPath.ofFun (fun t (a : cutoffAddresses (D + 1)) =>
      cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val)) ∂μ) =
      ∫⁻ w, ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
          f (joinedRestartPath θ D (P w, z.1.1, z.2.1))
        ∂((R (b / (P w).2.2.1 false) : Measure _).prod (R (b / (P w).2.2.1 true) : Measure _)) ∂μ := by
  intro α d g P M R hgood hM
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  have hb' : (0 : ℝ) < b := hb
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  rw [lintegral_eq_inactive_add_tsum_rawSplitEvent μ hd e 1 hb',
    lintegral_eq_inactive_add_tsum_rawSplitEvent μ hd e 1 hb']
  congr 1
  · apply lintegral_congr_ae
    let E := {w | ordinaryRawSplitIndex e 1 b (d w) = none}
    have hE : MeasurableSet E := ((measurable_ordinaryRawSplitIndex e 1 hb').comp hd)
      (measurableSet_singleton none)
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae hgood] with w hw hg
    have hn : ordinaryRawSplitIndex e 1 b (d w) = none := hw
    have H := ordinaryCellParent_eq_readout_when_inactive hξ e he θ D hv hb' hq0
      w hn hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
    change ∀ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
        (CadlagPath (cutoffAddresses D → ℝ) × Unit),
      joinedRestartPath θ D (P w, z.1.1, z.2.1) = CadlagPath.ofFun (fun t (a : cutoffAddresses (D + 1)) =>
        cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) a.val) at H
    simp only [H, lintegral_const, measure_univ, mul_one]
  · congr 1
    funext n
    let E := d ⁻¹' ordinaryRawSplitEvent e 1 b n
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let U (w : Ω) := originalSwitchTrees α zero_lt_one D₀ (e n) (d w)
      (fun j u => drivingArray hξ w (u ++ [j]))
    have hE : MeasurableSet E := hd (measurableSet_ordinaryRawSplitEvent e 1 hb' n)
    have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
    have hg := ae_firstRetainedRawSplit_switchReadoutsGood (α := α) hξ D₀ zero_lt_one hq hneg hb e n hM
    have hs : ∀ᵐ w ∂μ.restrict E,
        jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧ (∀ j : ℕ, 0 < ζ w [j]) ∧
        (∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) ∧
        WatchRetainedSplit b b (g w) (switchAge α 1 (H w)) ∧
        (∀ t < switchAge α 1 (H w), ¬ WatchRetainedSplit b b (g w) t) ∧
        SwitchReadoutsGood α zero_lt_one b (H w, U w) := by
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hE, hg] with w hw he hu
      obtain ⟨hs, hf⟩ := ordinaryRawSplitEvent_first_watch (α := α) zero_lt_one hb' he
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hs, hf, hu⟩
    have hh := lintegral_cellBinaryReadout_on_selected_raw_split hξ D₀ zero_lt_one hq hq0 hneg hb e n D hv f hf hs
    let J (h : ℝ≥0 × DLoc) :=
      ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
        f (joinedRestartPath θ D (rawSplitParent α speed zero_lt_one h, z.1.1, z.2.1))
        ∂((R (b / switchMass 1 h) : Measure _).prod (R (b / switchBirthSize α zero_lt_one h) : Measure _))
    let J' (h : ℝ≥0 × DLoc) := (if SwitchTaggedLive α zero_lt_one h then 1 else (0 : ℝ≥0∞)) * J h
    have hJ : Measurable J' :=
      (measurable_const.ite (measurableSet_switchTaggedLive α zero_lt_one) measurable_const).mul
        (measurable_lintegral_unitRestartJoin θ speed D zero_lt_one b M hf)
    calc
      _ = ∫⁻ h, J' h ∂(μ.restrict E).map H := hh
      _ = ∫⁻ w in E, J' (H w) ∂μ := lintegral_map hJ hH
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hE, hs] with w he hg
        have hgate : SwitchTaggedLive α zero_lt_one (H w) :=
          switchTaggedLive_of_firstRetainedRawSplit (α := α) zero_lt_one hb' hq0 (e n) (d w) he.1.2 hg.1 he.2
        rw [show P w = rawSplitParent α speed zero_lt_one (H w) from ordinaryCellParent_some θ speed e zero_lt_one he]
        simp only [J', hgate, ite_true, one_mul]
        rfl

/-- The expected joined cell test is almost-everywhere measurable
as a function of the original cell history. -/
theorem aemeasurable_lintegral_ordinaryCellParent_join
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {θ q b : ℝ} (hq0 : 0 ≤ q) (hb : 0 < b)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (D : ℕ)
    {speed : ℝ≥0} (hv : 0 < speed)
    {f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    let α := 1 - θ
    let d (w : Ω) := drivingArray hξ w []
    let g (w : Ω) := cell α 1 (ξ w) (ζ w) []
    let P (w : Ω) := ordinaryCellParent θ speed e zero_lt_one b (d w)
    let M := μ.map (drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let R := unitRestartObservationLaw θ speed D M
    (∀ᵐ w ∂μ, jumpPowerSum (g w) q ⊤ ≠ ⊤ ∧ IsCadlag (g w) ∧
      (∀ j : ℕ, 0 < ζ w [j]) ∧ (∀ t, (retainedBirths α 1 b (ξ w) (ζ w) t).Finite) ∧
      RegularWatchCutoff b (g w)) →
    AEPath μ (fun w t (i : cutoffAddresses (D + 1)) => cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) i.val) →
    AEMeasurable (fun w => ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
          f (joinedRestartPath θ D (P w, z.1.1, z.2.1))
        ∂((R (b / (P w).2.2.1 false) : Measure _).prod (R (b / (P w).2.2.1 true) : Measure _))) μ := by
  intro α d g P M R hgood hZ
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (drivingArray hξ)))
  let Z (w : Ω) := CadlagPath.ofFun (fun t (i : cutoffAddresses (D + 1)) =>
    cellBinaryReadout α 1 b (ξ w) (ζ w) (speed * t) i.val)
  have hZ' : AEMeasurable Z μ := hZ.aemeasurable_ofFun
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
  let T (a : Ω × Option ℕ) :=
    match a.2 with
    | none => f (hZ'.mk Z a.1)
    | some n => ∫⁻ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
                (CadlagPath (cutoffAddresses D → ℝ) × Unit),
          f (joinedRestartPath θ D (rawSplitParent α speed zero_lt_one (H n a.1), z.1.1, z.2.1))
        ∂((R (b / switchMass 1 (H n a.1)) : Measure _).prod
          (R (b / switchBirthSize α zero_lt_one (H n a.1)) : Measure _))
  have hT : Measurable T := by
    apply measurable_from_prod_countable_left
    intro i
    cases i with
    | none => exact hf.comp hZ'.measurable_mk
    | some n =>
      exact (measurable_lintegral_unitRestartJoin θ speed D zero_lt_one b M hf).comp
        ((measurable_jumpCutHistory (e n)).comp hd.fst)
  let I := ordinaryRawSplitIndex e 1 b ∘ d
  have hI : Measurable I := (measurable_ordinaryRawSplitIndex e 1 hb).comp hd
  refine (hT.comp (measurable_id.prodMk hI)).aemeasurable.congr ?_
  filter_upwards [hgood, hZ'.ae_eq_mk] with w hw hz
  change T (w, I w) = _
  cases h : ordinaryRawSplitIndex e 1 b (d w) with
  | none =>
    have H := ordinaryCellParent_eq_readout_when_inactive hξ e he θ D hv hb hq0
      w h hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
    change ∀ z : (CadlagPath (cutoffAddresses D → ℝ) × Unit) ×
        (CadlagPath (cutoffAddresses D → ℝ) × Unit),
      joinedRestartPath θ D (P w, z.1.1, z.2.1) = Z w at H
    simp only [I, Function.comp_apply, T, h, H, ← hz, lintegral_const, measure_univ, mul_one]
  | some n =>
    have hc := (ordinaryRawSplitIndex_eq_some_iff e 1 b (d w) n).mp h
    rw [show P w = rawSplitParent α speed zero_lt_one (H n w) from ordinaryCellParent_some θ speed e zero_lt_one hc]
    simp only [I, Function.comp_apply, T, h]
    rfl

end GrowthFragmentationMartingales.T68R
