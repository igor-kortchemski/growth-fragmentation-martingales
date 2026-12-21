/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.LabelReadback

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- At the root, test the first segment and the chosen daughter subtree
jointly with the side populations indexed by the frozen P7 labels. -/
@[expose] noncomputable def rootRankLabelTest (α x : ℝ) (S : Finset ℕ)
    (T : TagSegment × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞) (Y : DrivingArray) (j : ℕ) : ℝ≥0∞ :=
  T (birthSegment α x (Y []) j, fun u => Y (u ++ [j])) *
    ∏ k ∈ S, B k (sideFamily α x (fun u => (Y u).1.1) (fun u => (Y u).2) (fun _ => j) 0 k)

/-- The label test is a measurable observation on the root driver and its
daughter rows once the corresponding cut has been specified. -/
@[expose] noncomputable def cutLabelTest {x : ℝ} (α : ℝ) (hx : 0 < x)
    (D₀ : DrivingArray) (S : Finset ℕ) (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (i : JumpCutIndex) (d : KilledDriver) (D : ℕ → DrivingArray) : ℝ≥0∞ :=
  labelSwitchTest α hx S T B (jumpCutHistory i d.1, originalSwitchTrees α hx D₀ i d D)

theorem measurable_cutLabelTest {x : ℝ} (α : ℝ) (hx : 0 < x) (D₀ : DrivingArray)
    (S : Finset ℕ) {T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) (i : JumpCutIndex) :
    Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => cutLabelTest α hx D₀ S T B i p.1 p.2) :=
  (measurable_labelSwitchTest α hx S hT hB).comp
    ((((measurable_jumpCutHistory i).comp measurable_fst).comp measurable_fst).prodMk
      (measurable_originalSwitchTrees α hx D₀ i))

theorem cutLabelTest_eq_rootRankLabelTest {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (D₀ : DrivingArray) (S : Finset ℕ) (T : TagSegment × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞) (i : JumpCutIndex) (Y : DrivingArray) (j : ℕ)
    (hl : jumpCut i (Y []).1.1 < (Y []).2)
    (hf : jumpPowerSum (motherPath α x (Y [])) q ⊤ ≠ ⊤)
    (hj : negJumpTime (motherPath α x (Y [])) j = (switchAge α x (jumpCutHistory i (Y []).1) : ℝ≥0∞)) :
    cutLabelTest α hx D₀ S (fun p => T (switchBirthSegment α hx p.1, p.2)) B i
      (Y []) (fun k u => Y (u ++ [k])) = rootRankLabelTest α x S T B Y j := by
  classical
  let d := Y []
  let H := jumpCutHistory i d.1
  let s := switchAge α x H
  let f := (switchPrefix α hx H).1
  let D (k : ℕ) (u : Ulam) := Y (u ++ [k])
  let U := originalSwitchTrees α hx D₀ i d D
  have he : ∃ k, negJumpTime f k = (s : ℝ≥0∞) :=
    (switchSelected_iff_active hx hq i d hl hf .tagged).mp ⟨ENNReal.coe_ne_top, j, hj⟩
  have ht : U.2.1 = D j :=
    selectSwitchRows_tagged D₀ D (motherPath α x d) f _ hj
  change labelSwitchTest α hx S (fun p => T (switchBirthSegment α hx p.1, p.2)) B (H, U) = _
  have hh : ∃ k, negJumpTime (switchPrefix α hx H).1 k = (switchAge α x H : ℝ≥0∞) := he
  simp only [labelSwitchTest, hh, ite_true, rootRankLabelTest]
  rw [ht, switchBirthSegment_eq_birthSegment hx i d hl hj]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  have h := prefixSidePopulation_eq_sideFamily (ℓ := fun _ => j) (n := 0) (r := r)
    Y D₀ i hq (by simp [leafAncestor_zero, birthTime, ENNReal.zero_ne_top]) hj hx hl hf
  exact congrArg (B r) h.2

private theorem lintegral_cutWeight_mul_labelTest {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {α x q : ℝ} (hx : 0 < x)
    (D₀ : DrivingArray) (S : Finset ℕ)
    (T : (ℝ≥0 × DLoc) × DrivingArray → ℝ≥0∞)
    (B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞)
    (e : ℕ → JumpCutIndex) (n : ℕ) (Y : Ω → DrivingArray) :
    let d (w : Ω) := Y w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let D (w : Ω) (j : ℕ) (u : Ulam) := Y w (u ++ [j])
    let T' (p : (ℝ≥0 × DLoc) × DrivingArray) := switchBirthWeight α q hx p.1 * T p
    (∫⁻ w in {w | firstLiveJump e n (d w)}, switchBirthWeight α q hx (H w) *
        cutLabelTest α hx D₀ S T B (e n) (d w) (D w) ∂μ) =
      ∫⁻ w in {w | firstLiveJump e n (d w)}, cutLabelTest α hx D₀ S T' B (e n) (d w) (D w) ∂μ := by
  dsimp only
  apply lintegral_congr
  intro w
  simp only [cutLabelTest, labelSwitchTest]
  split_ifs <;> simp [mul_assoc]

set_option maxHeartbeats 450000 in
/-- The selected-daughter birth density on an ordinary tree gives the
one-step P7 product, jointly with its first segment and entire tagged
daughter subtree. -/
theorem lintegral_rootRankLabelTest {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (S : Finset ℕ)
    {T : TagSegment × DrivingArray → ℝ≥0∞} (hT : Measurable T)
    {B : ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    let Y := drivingArray hξ
    let d (w : Ω) : KilledDriver := Y w []
    let U (n : ℕ) := {w | firstLiveJump e n (d w)}
    let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
    let M := μ.map Y
    let T' (p : (ℝ≥0 × DLoc) × DrivingArray) :=
      switchBirthWeight α q hx p.1 * T (switchBirthSegment α hx p.1, p.2)
    (∫⁻ w, ∑' j, N20.daughterBirthWeight α q x (d w) j * rootRankLabelTest α x S T B (Y w) j ∂μ) =
      ∑' n, ∫⁻ H, labelSwitchMean α hx M S T' B H ∂(μ.restrict (U n)).map (H n) := by
  let Y := drivingArray hξ
  let d (w : Ω) : KilledDriver := Y w []
  let D (w : Ω) (j : ℕ) (u : Ulam) := Y w (u ++ [j])
  let U (n : ℕ) := {w | firstLiveJump e n (d w)}
  let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
  let jCut (w : Ω) (j : ℕ) := cutIndexOfRank (α := α) hx e he (d w) j
  let T₀ (p : (ℝ≥0 × DLoc) × DrivingArray) := T (switchBirthSegment α hx p.1, p.2)
  let T' (p : (ℝ≥0 × DLoc) × DrivingArray) := switchBirthWeight α q hx p.1 * T₀ p
  let F (w : Ω) (j : ℕ) := cutLabelTest α hx D₀ S T₀ B (e (jCut w j)) (d w) (D w)
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hD : Measurable D := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u =>
    (measurable_pi_apply (u ++ [j])).comp (measurable_drivingArray hξ)
  have hseg : Measurable (fun p : (ℝ≥0 × DLoc) × DrivingArray =>
      (switchBirthSegment α hx p.1, p.2)) :=
    ((measurable_switchBirthSegment α hx).comp measurable_fst).prodMk measurable_snd
  change Measurable (fun p : TagSegment × DrivingArray => T p) at hT
  have hT₀ : Measurable T₀ := hT.comp hseg
  have hF (j : ℕ) : Measurable (fun w => F w j) := by
    let G (p : (KilledDriver × (ℕ → DrivingArray)) × ℕ) := cutLabelTest α hx D₀ S T₀ B
      (e p.2) p.1.1 p.1.2
    have hG : Measurable G := measurable_from_prod_countable_left fun n =>
      measurable_cutLabelTest α hx D₀ S (T := T₀) (B := B) hT₀ hB (e n)
    have hJ : Measurable (fun w => jCut w j) := (measurable_cutIndexOfRank (α := α) hx e he j).comp hd
    change Measurable (G ∘ fun w => ((d w, D w), jCut w j))
    exact hG.comp ((hd.prodMk hD).prodMk hJ)
  have hfin : ∀ᵐ w ∂μ, jumpPowerSum (motherPath α x (d w)) q ⊤ ≠ ⊤ :=
    (ae_cell_jumpPowerSum_ne_top hξ hq hneg α x).mono fun w hw => hw []
  let G (n : ℕ) (w : Ω) := cutLabelTest α hx D₀ S T₀ B (e n) (d w) (D w)
  calc
    _ = ∫⁻ w, ∑' j, N20.daughterBirthWeight α q x (d w) j * F w j ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with w hw
      apply tsum_congr
      intro j
      by_cases hj : negJumpTime (motherPath α x (d w)) j = ⊤
      · rw [daughterBirthWeight_eq_zero_of_negJumpTime_eq_top (d w) hj, zero_mul, zero_mul]
      · have hk := firstLiveJump_cutIndexOfRank hx e he (d w) hj
        have htest := cutLabelTest_eq_rootRankLabelTest hx hq.1 D₀ S T B
          (e (jCut w j)) (Y w) j hk.1.2 hw hk.2.symm
        exact congrArg (N20.daughterBirthWeight α q x (d w) j * ·) htest.symm
    _ = ∑' n, ∫⁻ w in U n, switchBirthWeight α q hx (H n w) *
        F w (switchOriginalRank α x (e n) (d w)) ∂μ :=
      lintegral_daughterBirthWeight_eq_switchCuts hx hq.1 e he hd hfin hF
    _ = ∑' n, ∫⁻ w in U n, switchBirthWeight α q hx (H n w) * G n w ∂μ := by
      apply tsum_congr
      intro n
      apply lintegral_congr_ae
      have hU : MeasurableSet (U n) := hd (measurableSet_firstLiveJump e n)
      filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hfin (s := U n)] with w hw hf
      by_cases hb : 0 < switchBirthSize α hx (H n w)
      · have hage := negJumpTime_switchOriginalRank hx hq.1 (e n) (d w) hw.2 hf hb
        have hidx : jCut w (switchOriginalRank α x (e n) (d w)) = n :=
          cutIndexOfRank_eq hx e he (d w) hw hage
        change switchBirthWeight α q hx (H n w) * cutLabelTest α hx D₀ S T₀ B
          (e (jCut w (switchOriginalRank α x (e n) (d w)))) (d w) (D w) = _
        rw [hidx]
      · change ¬0 < switchBirthSize α hx (jumpCutHistory (e n) (d w).1) at hb
        unfold H switchBirthWeight N20.birthWeight
        rw [ite_eq_right hb, zero_mul, zero_mul]
    _ = ∑' n, ∫⁻ w in U n, cutLabelTest α hx D₀ S T' B (e n) (d w) (D w) ∂μ :=
      tsum_congr fun n => lintegral_cutWeight_mul_labelTest hx D₀ S T₀ B e n Y
    _ = _ := tsum_lintegral_weightedLabelSwitchTest hξ D₀ hx hq hneg e S hT₀ hB

end GrowthFragmentationMartingales.N21
