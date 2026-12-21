/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchWeight

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Original daughter rank at a cut, found by its physical birth time. -/
@[expose] noncomputable def switchOriginalRank (α x : ℝ) (i : JumpCutIndex) (d : KilledDriver) : ℕ :=
  alignedRank (negJumpTime (motherPath α x d)) (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞)

theorem measurable_switchOriginalRank (α x : ℝ) (i : JumpCutIndex) :
    Measurable (switchOriginalRank α x i) :=
  measurable_alignedRank
    (fun j => (measurable_ranked_cellProcess (x := fun _ => x) measurable_const
      measurable_fst measurable_snd α j).1)
    (measurable_coe_nnreal_ennreal.comp ((measurable_switchAge α x).comp
      ((measurable_jumpCutHistory i).comp measurable_fst)))

/-- The selected rank sees the age of a live cut with a positive birth. -/
theorem negJumpTime_switchOriginalRank {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (i : JumpCutIndex) (d : KilledDriver) (h : jumpCut i d.1.1 < d.2)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (hb : 0 < switchBirthSize α hx (jumpCutHistory i d.1)) :
    negJumpTime (motherPath α x d) (switchOriginalRank α x i d) =
      (switchAge α x (jumpCutHistory i d.1) : ℝ≥0∞) := by
  rw [switchBirthSize_jumpCutHistory hx i d h] at hb
  obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq hf hb
  exact alignedRank_spec ⟨j, negJumpTime_of_rank hj⟩

/-- Realized daughter ranks and the first cut representatives with a positive
birth are in bijection. -/
@[expose] noncomputable def switchCutsEquiv {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    {n : ℕ // firstLiveJump e n d ∧ 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1)} ≃
      {j : ℕ // negJumpTime (motherPath α x d) j ≠ ⊤} :=
  let ht (n : {n : ℕ // firstLiveJump e n d ∧ 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1)}) :=
    negJumpTime_switchOriginalRank hx hq (e n) d n.2.1.2 hf n.2.2
  Equiv.ofBijective (fun n => ⟨switchOriginalRank α x (e n) d, (ht n).trans_ne ENNReal.coe_ne_top⟩)
    (by
      constructor
      · intro n m h
        obtain ⟨k, _, hk⟩ := existsUnique_firstLiveJump_of_rank hx e he d
          ((ht n).trans_ne ENNReal.coe_ne_top)
        apply Subtype.ext
        exact (hk n ⟨n.2.1, (ht n).symm⟩).trans
          (hk m ⟨m.2.1, (ht m).symm.trans (congrArg (fun j =>
            negJumpTime (motherPath α x d) j.val) h).symm⟩).symm
      · intro j
        obtain ⟨n, hn, _⟩ := existsUnique_firstLiveJump_of_rank hx e he d j.2
        obtain ⟨t, hj⟩ := negJumpTime_ne_top_iff.mp j.2
        have hpos : 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1) := by
          rw [switchBirthSize_eq_negJumpSize hx (e n) d hn.1.2 hn.2.symm, negJumpSize_of_rank hj]
          exact hj.1
        let k : {n : ℕ // firstLiveJump e n d ∧ 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1)} :=
          ⟨n, hn.1, hpos⟩
        exact ⟨k, Subtype.ext (rank_eq_of_time_eq
          ((ht k).trans_ne ENNReal.coe_ne_top) ((ht k).trans hn.2))⟩)

theorem switchCutsEquiv_apply {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (n : {n : ℕ // firstLiveJump e n d ∧ 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1)}) :
    (switchCutsEquiv hx hq e he d hf n).val = switchOriginalRank α x (e n) d := rfl

private theorem daughterBirthWeight_eq_zero_of_absent {α q x : ℝ}
    (d : KilledDriver) {j : ℕ} (hj : negJumpTime (motherPath α x d) j = ⊤) :
    N20.daughterBirthWeight α q x d j = 0 := by
  have hn : ¬∃ t, IsRankedNegJump (motherPath α x d) j t :=
    fun h => (negJumpTime_ne_top_iff.mpr h) hj
  change N20.birthWeight q (negJumpSize (motherPath α x d) j) = 0
  rw [negJumpSize, ite_eq_right hn, N20.birthWeight, ite_eq_right (lt_irrefl _)]

/-- Reindex the daughter-weighted sum by all enumerated cuts, omitting repeats,
killed cuts and cuts without a daughter. -/
theorem tsum_daughterBirthWeight_eq_switchCuts {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) (F : ℕ → ℝ≥0∞) :
    (∑' j, N20.daughterBirthWeight α q x d j * F j) =
      ∑' n, (open Classical in if firstLiveJump e n d then
        switchBirthWeight α q hx (jumpCutHistory (e n) d.1) * F (switchOriginalRank α x (e n) d)
        else 0) := by
  classical
  let I := {j : ℕ | negJumpTime (motherPath α x d) j ≠ ⊤}
  let J := {n : ℕ | firstLiveJump e n d ∧ 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1)}
  let W (j : ℕ) := N20.daughterBirthWeight α q x d j * F j
  let V (n : ℕ) := switchBirthWeight α q hx (jumpCutHistory (e n) d.1) * F (switchOriginalRank α x (e n) d)
  have hI : (∑' j : I, W j) = ∑' j, W j := by
    rw [tsum_subtype]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ I
    · exact indicator_of_mem hj _
    · have htop : negJumpTime (motherPath α x d) j = ⊤ := not_ne_iff.mp hj
      rw [indicator_of_notMem hj]
      unfold W
      rw [daughterBirthWeight_eq_zero_of_absent d htop, zero_mul]
  have hJ : (∑' n : J, V n) = ∑' n, if firstLiveJump e n d then V n else 0 := by
    rw [tsum_subtype]
    apply tsum_congr
    intro n
    by_cases h : firstLiveJump e n d
    · rw [ite_eq_left h]
      by_cases hb : 0 < switchBirthSize α hx (jumpCutHistory (e n) d.1)
      · exact indicator_of_mem (show n ∈ J from ⟨h, hb⟩) _
      · rw [indicator_of_notMem (show n ∉ J from fun hn => hb hn.2)]
        unfold V
        rw [switchBirthWeight, N20.birthWeight, ite_eq_right hb, zero_mul]
    · rw [ite_eq_right h, indicator_of_notMem (show n ∉ J from fun hn => h hn.1)]
  change (∑' j, W j) = ∑' n, if firstLiveJump e n d then V n else 0
  refine hI.symm.trans (((switchCutsEquiv hx hq e he d hf).tsum_eq (fun j => W j)).symm.trans
    ((tsum_congr ?_).trans hJ))
  intro n
  change W (switchCutsEquiv hx hq e he d hf n).val = V n
  rw [switchCutsEquiv_apply]
  unfold W V
  rw [switchBirthWeight_eq_daughterBirthWeight hx (e n) d n.2.1.2
    (negJumpTime_switchOriginalRank hx hq (e n) d n.2.1.2 hf n.2.2)]

/-- Integrated cut decomposition of a measurable daughter test. Each term is
restricted to the event that the cut is the first live representative. -/
theorem lintegral_daughterBirthWeight_eq_switchCuts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {d : Ω → KilledDriver} (hd : Measurable d)
    (hf : ∀ᵐ w ∂μ, jumpPowerSum (motherPath α x (d w)) q ⊤ ≠ ⊤)
    {F : Ω → ℕ → ℝ≥0∞} (hF : ∀ j, Measurable (fun w => F w j)) :
    (∫⁻ w, ∑' j, N20.daughterBirthWeight α q x (d w) j * F w j ∂μ) =
      ∑' n, ∫⁻ w in {w | firstLiveJump e n (d w)},
        switchBirthWeight α q hx (jumpCutHistory (e n) (d w).1) *
          F w (switchOriginalRank α x (e n) (d w)) ∂μ := by
  classical
  let U (n : ℕ) := {w | firstLiveJump e n (d w)}
  let V (n : ℕ) (w : Ω) := switchBirthWeight α q hx (jumpCutHistory (e n) (d w).1) *
    F w (switchOriginalRank α x (e n) (d w))
  have hU (n : ℕ) : MeasurableSet (U n) := hd (measurableSet_firstLiveJump e n)
  have hV (n : ℕ) : Measurable (V n) :=
    ((measurable_switchBirthWeight α q hx).comp ((measurable_jumpCutHistory (e n)).comp hd.fst)).mul
      ((measurable_from_prod_countable_left (f := fun p : Ω × ℕ => F p.1 p.2) hF).comp
        (measurable_id.prodMk ((measurable_switchOriginalRank α x (e n)).comp hd)))
  calc
    _ = ∫⁻ w, ∑' n, (U n).indicator (V n) w ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf] with w hw
      rw [tsum_daughterBirthWeight_eq_switchCuts hx hq e he (d w) hw]
      rfl
    _ = _ := by
      rw [lintegral_tsum (fun n => ((hV n).indicator (hU n)).aemeasurable)]
      exact tsum_congr fun n => lintegral_indicator (hU n) (V n)

/-- The selected representative for an original rank, with index zero used
for absent ranks. -/
@[expose] def isRankCut {α x : ℝ} (e : ℕ → JumpCutIndex) (d : KilledDriver) (j n : ℕ) : Prop :=
  (firstLiveJump e n d ∧ (switchAge α x (jumpCutHistory (e n) d.1) : ℝ≥0∞) =
    negJumpTime (motherPath α x d) j) ∨ (negJumpTime (motherPath α x d) j = ⊤ ∧ n = 0)

theorem exists_isRankCut {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (d : KilledDriver) (j : ℕ) :
    ∃ n, isRankCut (α := α) (x := x) e d j n := by
  by_cases hj : negJumpTime (motherPath α x d) j = ⊤
  · exact ⟨0, Or.inr ⟨hj, rfl⟩⟩
  · obtain ⟨n, hn, _⟩ := existsUnique_firstLiveJump_of_rank hx e he d hj
    exact ⟨n, Or.inl hn⟩

@[expose] noncomputable def cutIndexOfRank {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (d : KilledDriver) (j : ℕ) : ℕ :=
  open Classical in Nat.find (exists_isRankCut (α := α) hx e he d j)

theorem measurable_cutIndexOfRank {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (j : ℕ) :
    Measurable (fun d => cutIndexOfRank (α := α) hx e he d j) := by
  classical
  have ht := (measurable_ranked_cellProcess (x := fun _ => x) measurable_const
    measurable_fst measurable_snd α j).1
  unfold cutIndexOfRank
  apply measurable_find (fun d => exists_isRankCut (α := α) hx e he d j)
  intro n
  have hs : Measurable (fun d : KilledDriver => (switchAge α x (jumpCutHistory (e n) d.1) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp
      ((measurable_switchAge α x).comp ((measurable_jumpCutHistory (e n)).comp measurable_fst))
  exact ((measurableSet_firstLiveJump e n).inter (measurableSet_eq_fun hs ht)).union
    ((measurableSet_eq_fun ht measurable_const).inter
      (measurableSet_setOfPred.mpr measurable_const))

theorem cutIndexOfRank_eq {α x : ℝ} (hx : 0 < x) (e : ℕ → JumpCutIndex)
    (he : Function.Surjective e) (d : KilledDriver) {j n : ℕ} (hn : firstLiveJump e n d)
    (ht : negJumpTime (motherPath α x d) j =
      (switchAge α x (jumpCutHistory (e n) d.1) : ℝ≥0∞)) :
    cutIndexOfRank (α := α) hx e he d j = n := by
  classical
  have hf := ht.trans_ne ENNReal.coe_ne_top
  obtain ⟨v, _, hv⟩ := existsUnique_firstLiveJump_of_rank hx e he d hf
  have hcut : isRankCut (α := α) (x := x) e d j (cutIndexOfRank (α := α) hx e he d j) :=
    Nat.find_spec (exists_isRankCut hx e he d j)
  rcases hcut with hcut | ⟨h, _⟩
  · exact (hv _ hcut).trans (hv n ⟨hn, ht.symm⟩).symm
  · exact (hf h).elim

theorem firstLiveJump_cutIndexOfRank {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (d : KilledDriver) {j : ℕ}
    (hj : negJumpTime (motherPath α x d) j ≠ ⊤) :
    let n := cutIndexOfRank (α := α) hx e he d j
    firstLiveJump e n d ∧ (switchAge α x (jumpCutHistory (e n) d.1) : ℝ≥0∞) =
      negJumpTime (motherPath α x d) j := by
  classical
  have h : isRankCut (α := α) (x := x) e d j (cutIndexOfRank (α := α) hx e he d j) :=
    Nat.find_spec (exists_isRankCut hx e he d j)
  exact h.resolve_right fun h => hj h.1

theorem daughterBirthWeight_eq_zero_of_negJumpTime_eq_top {α q x : ℝ}
    (d : KilledDriver) {j : ℕ} (hj : negJumpTime (motherPath α x d) j = ⊤) :
    N20.daughterBirthWeight α q x d j = 0 := daughterBirthWeight_eq_zero_of_absent d hj

end GrowthFragmentationMartingales.N21
