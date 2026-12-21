/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.BirthMass
public import GrowthFragmentationMartingales.Proofs.P41.FiniteCylinder
public import GrowthFragmentationMartingales.Proofs.L32.CutIntegral

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N20

open N6

/-- The sum of the mother's daughter birth weights strictly after the cut. -/
noncomputable def futureDaughterMass (α x q : ℝ) (t : ℝ≥0) (d : KilledDriver) : ℝ≥0∞ :=
  ∑' j, if (t : ℝ≥0∞) < negJumpTime (motherPath α x d) j then
    daughterBirthWeight α q x d j else 0

theorem measurable_futureDaughterMass (α x q : ℝ) (t : ℝ≥0) :
    Measurable (futureDaughterMass α x q t) := by
  apply Measurable.tsum
  intro j
  have hm := measurable_ranked_cellProcess (x := fun _ : KilledDriver => x)
    measurable_const measurable_fst measurable_snd α j
  exact ((measurable_birthWeight q).comp hm.2).ite (measurableSet_lt measurable_const hm.1) measurable_const

/-- The weights after the cut are the weights of the restarted mother's daughters. -/
theorem futureDaughterMass_eq_restart {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    {t : ℝ≥0} (d : KilledDriver) (h : 0 < motherPath α x d t)
    (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    futureDaughterMass α x q t d =
      ∑' j, daughterBirthWeight α q (motherPath α x d t) (motherRestartDriver α x t d) j := by
  classical
  let X := motherPath α x d
  let Y := restartedMother α x t d
  obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks hx hq d h hf
  let W (f : Path) (j : ℕ) := birthWeight q (negJumpSize f j)
  change (∑' j, if (t : ℝ≥0∞) < negJumpTime X j then W X j else 0) = ∑' j, W Y j
  have hxsum : (∑' j : {j : ℕ // ∃ s > t, IsRankedNegJump X j s}, W X j) =
      ∑' j, if (t : ℝ≥0∞) < negJumpTime X j then W X j else 0 := by
    refine (tsum_subtype {j : ℕ | ∃ s > t, IsRankedNegJump X j s} (W X)).trans ?_
    apply tsum_congr
    intro j
    by_cases hj : ∃ s, IsRankedNegJump X j s
    · obtain ⟨s, hs⟩ := hj
      have heq : (∃ r > t, IsRankedNegJump X j r) ↔ t < s := by
        constructor
        · rintro ⟨r, hr, hrs⟩
          exact (isRankedNegJump_unique hs hrs).symm ▸ hr
        · exact fun hr => ⟨s, hr, hs⟩
      simp [indicator_apply, heq, negJumpTime_of_rank hs]
    · simp [show ¬ ∃ s > t, IsRankedNegJump X j s from
        fun ⟨s, _, hs⟩ => hj ⟨s, hs⟩, W, negJumpSize_eq_zero_of_unranked hj, birthWeight]
  have hysum : (∑' j : {j : ℕ // ∃ s, IsRankedNegJump Y j s}, W Y j) = ∑' j, W Y j := by
    refine (tsum_subtype {j : ℕ | ∃ s, IsRankedNegJump Y j s} (W Y)).trans ?_
    apply tsum_congr
    intro j
    by_cases hj : ∃ s, IsRankedNegJump Y j s <;>
      simp [hj, W, negJumpSize_eq_zero_of_unranked, birthWeight]
  rw [← hxsum, ← hysum, ← e.tsum_eq (fun j => W X j)]
  exact tsum_congr fun j => congrArg (birthWeight q) (he j).2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

set_option maxHeartbeats 600000 in
/-- Cutting the living mother at time `t` replaces her future daughter mass by her current
power weight, even jointly with an event of the entire enriched history. -/
theorem lintegral_futureDaughterMass_past (hξ : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0)
    {B : Set (Iic t → Measure (ℝ × ℕ))} (hB : MeasurableSet B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let R (w : Ω) := drivingArray hξ w []
    (∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B,
      liveTest f (motherPath α x (R w) t) * futureDaughterMass α x q t (R w) ∂μ) =
      ∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B,
        liveTest f (motherPath α x (R w) t) * birthWeight q (motherPath α x (R w) t) ∂μ := by
  classical
  let R (w : Ω) := drivingArray hξ w []
  let X (d : KilledDriver) := motherPath α x d t
  let A := enrichedPast α x ξ ζ t ⁻¹' B
  let E := {w : Ω | 0 < X (R w)}
  have hR : Measurable R := (measurable_drivingArray hξ).eval (a := [])
  have hX : Measurable X := measurable_motherEval α x t
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hX.comp hR)
  have hPast : Measurable (enrichedPast α x ξ ζ t) := Measurable.of_eval fun s : Iic t =>
    Measurable.eval (a := (s : ℝ≥0)) (measurable_enrichedPop hξ α x)
  have hA : MeasurableSet A := hPast hB
  obtain ⟨K, hK, hobs⟩ := exists_enrichedPast_weight hξ hx hq hneg t hB
  let V (w : Ω) (s : Iic t) := motherPath α x (R w) s
  let F (d : KilledDriver) := liveTest f (X d) * futureDaughterMass α x q t d
  let G (d : KilledDriver) := liveTest f (X d) * birthWeight q (X d)
  have hF : Measurable F := ((measurable_liveTest hf).comp hX).mul (measurable_futureDaughterMass α x q t)
  have hG : Measurable G := ((measurable_liveTest hf).comp hX).mul ((measurable_birthWeight q).comp hX)
  have hrestrict (L : KilledDriver → ℝ≥0∞) (hL : ∀ d, ¬ 0 < X d → L d = 0) :
      (∫⁻ w in A, L (R w) ∂μ) = ∫⁻ w in A ∩ E, L (R w) ∂μ := by
    rw [← lintegral_indicator hA, ← lintegral_indicator (hA.inter hE)]
    apply lintegral_congr
    intro w
    by_cases he : w ∈ E
    · simp [indicator_apply, he]
    · simp [indicator_apply, he, hL (R w) he]
  change (∫⁻ w in A, F (R w) ∂μ) = ∫⁻ w in A, G (R w) ∂μ
  rw [hrestrict F (fun d hd => by simp [F, liveTest, hd]),
    hrestrict G (fun d hd => by simp [G, liveTest, hd]), hobs F hF, hobs G hG]
  let J (p : ((Iic t → ℝ) × DLoc) × KilledDriver) :=
    (liveTest f (p.1.1 ⟨t, le_rfl⟩) * K p.1.1) *
      ∑' j, daughterBirthWeight α q (p.1.1 ⟨t, le_rfl⟩) p.2 j
  have hJ : Measurable J := by
    have hs : Measurable (fun p : ((Iic t → ℝ) × DLoc) × KilledDriver => p.1.1 ⟨t, le_rfl⟩) :=
      measurable_fst.fst.eval
    exact (((measurable_liveTest hf).comp hs).mul (hK.comp measurable_fst.fst)).mul
      (Measurable.tsum fun j => (measurable_daughterBirthWeight α q).comp
        (hs.prodMk (measurable_snd.prodMk measurable_const)))
  have hfin : ∀ᵐ w ∂μ.restrict E, jumpPowerSum (motherPath α x (R w)) q ⊤ ≠ ⊤ :=
    ae_restrict_of_ae ((ae_cell_jumpPowerSum_ne_top hξ hq hneg α x).mono (fun w hw => hw []))
  calc
    _ = ∫⁻ w in E, J ((V w, stoppedMother (α := α) hx t (R w)), motherRestartDriver α x t (R w)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfin, ae_restrict_mem hE] with w hw he
      change 0 < X (R w) at he
      change F (R w) * K (V w) = J ((V w, _), _)
      simp only [F, J, X, V]
      rw [futureDaughterMass_eq_restart hx hq.1 (R w) he hw]
      ac_rfl
    _ = ∫⁻ w in E, ∫⁻ d, J ((V w, stoppedMother (α := α) hx t (R w)), d) ∂μ.map R ∂μ :=
      lintegral_motherRestartDriver_with_prefix (hξ.isDriver []) hx t J hJ
    _ = _ := by
      apply setLIntegral_congr_fun hE
      intro w hw
      have hW : Measurable (fun d : KilledDriver => ∑' j,
          daughterBirthWeight α q (X (R w)) d j) := Measurable.tsum fun j =>
        (measurable_daughterBirthWeight α q).comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      change (∫⁻ d, (liveTest f (X (R w)) * K (V w)) *
        (∑' j, daughterBirthWeight α q (X (R w)) d j) ∂μ.map R) = G (R w) * K (V w)
      have hmean : (∫⁻ a, ∑' j, daughterBirthWeight α q (X (R w)) (R a) j ∂μ) =
          ENNReal.ofReal (X (R w) ^ q) :=
        lintegral_tsum_daughterBirthWeight (α := α) (hξ.isDriver []) hq hneg hw
      rw [lintegral_const_mul _ hW, lintegral_map hW hR, hmean]
      simp only [G, birthWeight, ite_eq_left (show 0 < X (R w) from hw)]
      ac_rfl

end GrowthFragmentationMartingales.N20
