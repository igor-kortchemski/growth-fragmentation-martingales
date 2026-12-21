/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.FreezeArea
public import GrowthFragmentationMartingales.Proofs.T68P.FreezeEndpoints
public import GrowthFragmentationMartingales.Proofs.T68P.SwitchMixture

/-!
Identify the split and freeze weights in both time coordinates on the same driver.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open LampertiPath PlanarMapsGrowthFragmentations.Xi K4InverseSampling Corollary19Node
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N17 N21 T68R

abbrev StrictJumpPrefix (g : Path) (s : ℝ≥0) :=
  {t : ℝ≥0 // t < s ∧ 0 < negJump g t}

@[expose] noncomputable def strictJumpPrefixWeight (q : ℝ) (g : Path) (s : ℝ≥0) : ℝ≥0∞ :=
  ∑' t : StrictJumpPrefix g s, ENNReal.ofReal (negJump g t ^ q)

private theorem tsum_eq_subtype_of_zero {ι : Type*} (S : Set ι) (f : ι → ℝ≥0∞)
    (hf : ∀ i ∉ S, f i = 0) : (∑' i, f i) = ∑' i : S, f i := by
  rw [tsum_subtype]
  exact tsum_congr (fun i => (Set.indicator_apply_eq_self.mpr fun h => hf i h).symm)

private theorem strictBirthPrefixWeight_eq
    {q : ℝ} (hq : 0 ≤ q) {g : Path} (hfin : jumpPowerSum g q ⊤ ≠ ⊤) (s : ℝ≥0) :
    (∑' j, if negJumpTime g j < (s : ℝ≥0∞) then N20.birthWeight q (negJumpSize g j) else 0) =
      strictJumpPrefixWeight q g s := by
  let I := {j : ℕ // negJumpTime g j < (s : ℝ≥0∞)}
  have ex (j : I) := negJumpTime_ne_top_iff.mp (ne_top_of_lt j.property)
  let t (j : I) := (ex j).choose
  have ht (j : I) := (ex j).choose_spec
  have hts (j : I) : t j < s := by
    have H := j.property
    rwa [negJumpTime_of_rank (ht j), ENNReal.coe_lt_coe] at H
  let A (j : I) : StrictJumpPrefix g s := ⟨t j, hts j, (ht j).1⟩
  have hi : Function.Injective A := by
    intro i j he
    have ht' : t i = t j := congrArg Subtype.val he
    apply Subtype.ext
    apply rank_eq_of_time_eq (ne_top_of_lt i.property)
    rw [negJumpTime_of_rank (ht i), negJumpTime_of_rank (ht j)]
    exact congrArg (fun u : ℝ≥0 => (u : ℝ≥0∞)) ht'
  have hs : Function.Surjective A := by
    intro r
    obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq hfin r.property.2
    have he : negJumpTime g j = (r.val : ℝ≥0∞) := negJumpTime_of_rank hj
    let j' : I := ⟨j, he.symm ▸ ENNReal.coe_lt_coe.mpr r.property.1⟩
    refine ⟨j', Subtype.ext (ENNReal.coe_injective ?_)⟩
    exact (negJumpTime_of_rank (ht j')).symm.trans he
  let e := Equiv.ofBijective A ⟨hi, hs⟩
  rw [strictJumpPrefixWeight, ← e.tsum_eq]
  rw [tsum_eq_subtype_of_zero {j | negJumpTime g j < (s : ℝ≥0∞)}
    (fun j => if negJumpTime g j < (s : ℝ≥0∞) then N20.birthWeight q (negJumpSize g j) else 0)
    (fun j hj => ite_eq_right hj)]
  apply tsum_congr
  intro j
  change (if negJumpTime g j < (s : ℝ≥0∞) then N20.birthWeight q (negJumpSize g j) else 0) =
    ENNReal.ofReal (negJump g (t j) ^ q)
  rw [ite_eq_left (show negJumpTime g j < (s : ℝ≥0∞) from j.property),
    negJumpSize_of_rank (ht j), N20.birthWeight, ite_eq_left (ht j).1]

theorem stoppedRankWeights_tsum_eq_strictJumpPrefixWeight
    {α q : ℝ} (hq : 0 ≤ q) (i : JumpCutIndex) (d : KilledDriver)
    (h : jumpCut i d.1.1 < d.2) (hfin : jumpPowerSum (motherPath α 1 d) q ⊤ ≠ ⊤) :
    let H := jumpCutHistory i d.1
    let s := switchAge α 1 H
    (∑' j, if negJumpTime (switchPrefix α one_pos H).1 j < (s : ℝ≥0∞) then
      N20.birthWeight q (negJumpSize (switchPrefix α one_pos H).1 j) else 0) = strictJumpPrefixWeight q (motherPath α 1 d) s := by
  intro H s
  let f := motherPath α 1 d
  let g := (switchPrefix α one_pos H).1
  have he : g = fun t => f (min t s) := switchPrefix_jumpCutHistory one_pos i d h
  have hcad : IsCadlag (fun t => f (min t s)) := he ▸ (switchPrefix α one_pos H).2
  have hj (t : ℝ≥0) : negJump g t = if t ≤ s then negJump f t else 0 := by
    rw [he, negJump_stop hcad]
  have hle : jumpPowerSum g q ⊤ ≤ jumpPowerSum f q ⊤ := by
    apply ENNReal.tsum_le_tsum
    intro t
    rw [hj t]
    by_cases ht : t ≤ s <;> simp [ht]
  have hRank : (∑' j, if negJumpTime (switchPrefix α one_pos H).1 j < (s : ℝ≥0∞) then
      N20.birthWeight q (negJumpSize (switchPrefix α one_pos H).1 j) else 0) = strictJumpPrefixWeight q g s :=
    strictBirthPrefixWeight_eq hq (ne_top_of_le_ne_top hfin hle) s
  rw [hRank]
  symm
  let E : StrictJumpPrefix f s ≃ StrictJumpPrefix g s :=
    Equiv.subtypeEquivRight fun t => by
      by_cases ht : t < s
      · rw [hj, ite_eq_left ht.le]
      · simp [ht]
  unfold strictJumpPrefixWeight
  rw [← E.tsum_eq]
  apply tsum_congr
  intro t
  change ENNReal.ofReal (negJump f t ^ q) = ENNReal.ofReal (negJump g t ^ q)
  rw [hj, ite_eq_left t.property.1.le]

private abbrev StrictDriverPrefix (y : Path) (a : ℝ≥0) (ζ : ℝ≥0∞) :=
  {t : ℝ≥0 // t < a ∧ 0 < t ∧ (t : ℝ≥0∞) < ζ ∧ signedJump y t < 0}

private noncomputable def strictDriverPrefixEquiv
    (α : ℝ) (y : DLoc) (a : ℝ≥0) (ζ : ℝ≥0∞) :
    StrictDriverPrefix y.1 a ζ ≃ StrictJumpPrefix (cellProcess α 1 y.1 ζ) (eventTime α 1 y.1 a) :=
  Equiv.ofBijective
    (fun t => ⟨eventTime α 1 y.1 t.val,
      eventTime_strictMono y.2 one_pos t.property.1,
      (negJump_eventTime_pos_iff y.2 one_pos t.property.2.1 t.property.2.2.1).2 t.property.2.2.2⟩)
    ⟨fun _ _ h => Subtype.ext ((eventTime_strictMono y.2 one_pos).injective (congrArg Subtype.val h)),
      fun t => by
        have h0 : 0 < t.val := pos_of_ne_zero fun ht => by
          have hp := t.property.2
          rw [ht, negJump_zero] at hp
          exact (lt_irrefl _ hp)
        obtain ⟨r, hr0, hrζ, hrj, hr⟩ := exists_eventTime_of_negJump_pos y.2 one_pos h0 t.property.2
        have hra := (eventTime_strictMono y.2 one_pos).lt_iff_lt.mp (hr.symm ▸ t.property.1)
        exact ⟨⟨r, hra, hr0, hrζ, hrj⟩, Subtype.ext hr⟩⟩

theorem strictJumpPrefixWeight_eventTime_eq
    (q α β : ℝ) (y : DLoc) (a : ℝ≥0) (ζ : ℝ≥0∞) :
    strictJumpPrefixWeight q (cellProcess α 1 y.1 ζ) (eventTime α 1 y.1 a) =
      strictJumpPrefixWeight q (cellProcess β 1 y.1 ζ) (eventTime β 1 y.1 a) := by
  unfold strictJumpPrefixWeight
  rw [← (strictDriverPrefixEquiv α y a ζ).tsum_eq,
    ← (strictDriverPrefixEquiv β y a ζ).tsum_eq]
  apply tsum_congr
  intro t
  change ENNReal.ofReal (negJump (cellProcess α 1 y.1 ζ) (eventTime α 1 y.1 t) ^ q) =
    ENNReal.ofReal (negJump (cellProcess β 1 y.1 ζ) (eventTime β 1 y.1 t) ^ q)
  rw [negJump_eventTime y.2 one_pos t.property.2.1 t.property.2.2.1,
    negJump_eventTime y.2 one_pos t.property.2.1 t.property.2.2.1]

theorem strictJumpPrefixWeight_scaleTime
    (q : ℝ) (g : Path) {v : ℝ≥0} (hv : 0 < v) (s : ℝ≥0) :
    strictJumpPrefixWeight q (fun t => g (v * t)) (s / v) = strictJumpPrefixWeight q g s := by
  let e : StrictJumpPrefix (fun t => g (v * t)) (s / v) ≃ StrictJumpPrefix g s :=
    (Equiv.mulLeft₀ v hv.ne').subtypeEquiv fun t => by
      change (t < s / v ∧ 0 < negJump (fun t => g (v * t)) t) ↔ (v * t < s ∧ 0 < negJump g (v * t))
      rw [show (fun t => g (v * t)) = (fun t => (1 : ℝ) * g (v * t)) by simp,
        N28.negJump_scale g one_pos hv, one_mul, lt_div_iff₀ hv, mul_comm t v]
  unfold strictJumpPrefixWeight
  rw [← e.tsum_eq]
  apply tsum_congr
  intro t
  change ENNReal.ofReal (negJump (fun t => g (v * t)) t ^ q) = ENNReal.ofReal (negJump g (v * t) ^ q)
  simpa only [one_mul] using congrArg (fun m : ℝ => ENNReal.ofReal (m ^ q))
    (N28.negJump_scale g one_pos hv t.val)

/-- Record the pre-split weights and both restart masses in the raw
peeling-clock units used by the discrete coupling. -/
theorem stoppedRankWeights_and_switchMasses_eq_peelingClock
    {α β q : ℝ} (hq : 0 ≤ q) {v : ℝ≥0} (hv : 0 < v) (i : JumpCutIndex) (d : KilledDriver)
    (h : jumpCut i d.1.1 < d.2) (hfin : jumpPowerSum (motherPath α 1 d) q ⊤ ≠ ⊤) :
    let H := jumpCutHistory i d.1
    let a := (jumpCut i d.1.1).toNNReal
    let s := eventTime β 1 d.1.1 a / v
    let g (t : ℝ≥0) := cellProcess β 1 d.1.1 d.2 (v * t)
    let T := switchAge α 1 H
    (∑' j, if negJumpTime (switchPrefix α one_pos H).1 j < (T : ℝ≥0∞) then
      N20.birthWeight q (negJumpSize (switchPrefix α one_pos H).1 j) else 0) =
      strictJumpPrefixWeight q g s ∧
        switchMass 1 H = g s ∧ switchBirthSize α one_pos H = negJump g s := by
  intro H a s g T
  have ha : (a : ℝ≥0∞) < d.2 := (ENNReal.coe_toNNReal (ne_top_of_lt h)).trans_lt h
  have hvs : v * s = eventTime β 1 d.1.1 a := mul_div_cancel₀ _ hv.ne'
  have ht : T = eventTime α 1 d.1.1 a := switchAge_jumpCutHistory α 1 i d.1
  refine ⟨?_, ?_, ?_⟩
  · rw [stoppedRankWeights_tsum_eq_strictJumpPrefixWeight hq i d h hfin]
    change strictJumpPrefixWeight q (cellProcess α 1 d.1.1 d.2) T = _
    rw [ht, strictJumpPrefixWeight_eventTime_eq q α β d.1 a d.2]
    exact (strictJumpPrefixWeight_scaleTime q (cellProcess β 1 d.1.1 d.2) hv
      (eventTime β 1 d.1.1 a)).symm
  · rw [switchMass_jumpCutHistory]
    change 1 * Real.exp (d.1.1 a) = cellProcess β 1 d.1.1 d.2 (v * s)
    rw [hvs, cellProcess_eventTime d.1.2 one_pos ha]
  · have hh := N28.negJump_scale (cellProcess β 1 d.1.1 d.2) one_pos hv s
    rw [one_mul, hvs] at hh
    rw [switchBirthSize_jumpCutHistory one_pos i d h]
    change negJump (cellProcess α 1 d.1.1 d.2) T = negJump g s
    rw [ht]
    have Hg : negJump g s = negJump (cellProcess β 1 d.1.1 d.2) (eventTime β 1 d.1.1 a) := by
      simpa only [one_mul] using hh
    rw [Hg]
    rcases eq_or_ne a 0 with hz | hz
    · simp [hz, eventTime_zero, negJump_zero]
    · rw [negJump_eventTime d.1.2 one_pos (pos_of_ne_zero hz) ha,
        negJump_eventTime d.1.2 one_pos (pos_of_ne_zero hz) ha]

/-- The full projected freeze weight agrees in cell-time and peeling-time
units, including both terminal powers. -/
theorem freezeProjectionWeight_eq_peelingClock
    (α β q : ℝ) {v : ℝ≥0} (hv : 0 < v) (y : DLoc)
    {ζ : ℝ≥0∞} {a : ℝ≥0} (ha : (a : ℝ≥0∞) < ζ) :
    let s := eventTime α 1 y.1 a
    let s' := eventTime β 1 y.1 a / v
    let X := cellProcess α 1 y.1 ζ
    let G (t : ℝ≥0) := cellProcess β 1 y.1 ζ (v * t)
    strictJumpPrefixWeight q X s + N20.birthWeight q (drop X s) + N20.birthWeight q (X s) =
      strictJumpPrefixWeight q G s' + N20.birthWeight q (G s') + N20.birthWeight q (drop G s') := by
  intro s s' X G
  let Y := cellProcess β 1 y.1 ζ
  have hvs : v * s' = eventTime β 1 y.1 a := mul_div_cancel₀ _ hv.ne'
  have hJump : strictJumpPrefixWeight q X s = strictJumpPrefixWeight q G s' := by
    exact (strictJumpPrefixWeight_eventTime_eq q α β y a ζ).trans
      (strictJumpPrefixWeight_scaleTime q Y hv (eventTime β 1 y.1 a)).symm
  have hValue : X s = G s' := by
    change cellProcess α 1 y.1 ζ (eventTime α 1 y.1 a) = cellProcess β 1 y.1 ζ (v * s')
    rw [hvs, cellProcess_eventTime y.2 one_pos ha, cellProcess_eventTime y.2 one_pos ha]
  have hDrop : drop X s = drop G s' := by
    calc
      _ = rawMassDrop 1 y.1 a := (rawMassDrop_eq_drop_eventTime y.2 one_pos ha).symm
      _ = drop Y (eventTime β 1 y.1 a) := rawMassDrop_eq_drop_eventTime y.2 one_pos ha
      _ = _ := by
        have hleft := N28.leftLim_scale Y one_pos hv s'
        simp only [one_mul, hvs] at hleft
        rw [drop, drop, show G s' = Y (eventTime β 1 y.1 a) by
          change Y (v * s') = _
          rw [hvs]]
        rw [hleft]
  rw [hJump, hDrop, hValue]
  ac_rfl

/-- The first live lower passage occurs at the same Lévy time on the
physical cell clock and on any positively accelerated peeling clock. -/
theorem watchFreezeTime_accelerated_eq_lowerPassage
    {β b : ℝ} (hb : 0 < b) (y : DLoc) (ζ : ℝ≥0∞) {v : ℝ≥0} (hv : 0 < v) :
    let τ := upperPassage (-Real.log b) (fun t => -y.1 t)
    let X := cellProcess β 1 y.1 ζ
    IsCadlag X → RegularWatchCutoff b X → τ < ζ →
    watchFreezeTime b (fun t => X (v * t)) = ((eventTime β 1 y.1 τ.toNNReal / v : ℝ≥0) : ℝ≥0∞) := by
  intro τ X hc hr hlive
  have H : watchFreezeTime b X = (eventTime β 1 y.1 τ.toNNReal : ℝ≥0∞) :=
    watchFreezeTime_eq_lowerPassage_eventTime (α := β) hb y ζ hc hr hlive
  have hs := watchFreezeTime_mul_scale X b (x := 1) (d := v⁻¹) one_pos (inv_pos.mpr hv)
  rw [NNReal.coe_one, div_one, H] at hs
  simpa only [NNReal.coe_one, one_mul, mul_one, inv_one, inv_inv, div_one, div_inv_eq_mul, mul_comm,
    ENNReal.coe_mul, ENNReal.coe_inv, div_eq_mul_inv] using hs

theorem watchRetainedSplit_accelerated_iff
    {a b : ℝ} (X : Path) {v : ℝ≥0} (hv : 0 < v) (t : ℝ≥0) :
    WatchRetainedSplit a b (fun u => X (v * u)) t ↔ WatchRetainedSplit a b X (v * t) := by
  have he : drop (fun u => X (v * u)) t = drop X (v * t) := by
    have H := N28.leftLim_scale X one_pos hv t
    simp only [one_mul] at H
    rw [drop, drop, H]
  constructor
  · intro h
    refine ⟨he ▸ h.1, fun s hs => ?_⟩
    have hst : s / v ≤ t := (div_le_iff₀ hv).mpr (by rwa [mul_comm])
    have H := h.2 (s / v) hst
    change b < X (v * (s / v)) at H
    rwa [mul_div_cancel₀ _ hv.ne'] at H
  · intro h
    exact ⟨he.symm ▸ h.1, fun s hs => h.2 (v * s) (mul_le_mul_of_nonneg_left hs zero_le)⟩

/-- The area projection computed at a genuine live freeze is dominated
by the liminf of the discrete halted densities on a matched peeling mesh. -/
theorem freezeProjectionWeight_le_liminf_cutoffHaltAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K : ℕ → ℕ) {α β b : ℝ} (hb : 0 < b)
    (y : DLoc) {ζ : ℝ≥0∞} {v : ℝ≥0} (hv : 0 < v) :
    let τ := upperPassage (-Real.log b) (fun u => -y.1 u)
    let X := cellProcess α 1 y.1 ζ
    let Y := cellProcess β 1 y.1 ζ
    let g (t : ℝ≥0) := Y (v * t)
    let s := eventTime α 1 y.1 τ.toNNReal
    0 < τ → τ < ζ →
    IsCadlag Y → RegularWatchCutoff b Y →
    IsCadlag g → RegularWatchCutoff b g → b < g 0 →
    (∀ t, ¬ WatchRetainedSplit b b g t) →
    J1Tendsto (fun n => meshPath (Real.toNNReal ((p n : ℝ) ^ θ))
      (fun i => (T68.layerAlgorithm.perimLargest (m n) i : ℝ) / p n)) g →
    Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
    strictJumpPrefixWeight (θ + 1 / 2) X s + N20.birthWeight (θ + 1 / 2) (drop X s) +
      N20.birthWeight (θ + 1 / 2) (X s) ≤
      liminf (fun n => cutoffHaltAreaDensity q γ (p n) (K n) (m n)) atTop := by
  intro τ X Y g s hτ hlive hY hYreg hg hgreg hstart hno hlim hK
  let s' := eventTime β 1 y.1 τ.toNNReal / v
  have ha : (τ.toNNReal : ℝ≥0∞) < ζ := (ENNReal.coe_toNNReal (ne_top_of_lt hlive)).trans_lt hlive
  have hτ' : 0 < τ.toNNReal := ENNReal.toNNReal_pos hτ.ne' (ne_top_of_lt hlive)
  have hs' : 0 < s' := div_pos
    (by simpa only [eventTime_zero] using (eventTime_strictMono (α := β) y.2 one_pos hτ')) hv
  have hfreeze : watchFreezeTime b g = (s' : ℝ≥0∞) :=
    watchFreezeTime_accelerated_eq_lowerPassage hb y ζ hv hY hYreg hlive
  rw [freezeProjectionWeight_eq_peelingClock α β (θ + 1 / 2) hv y ha]
  exact jumpPowers_add_terminal_le_liminf_cutoffHaltAreaDensity hq hpos hp m K hg hlim hb hgreg
    hstart hK hs' hfreeze hno

end GrowthFragmentationMartingales.T68P
