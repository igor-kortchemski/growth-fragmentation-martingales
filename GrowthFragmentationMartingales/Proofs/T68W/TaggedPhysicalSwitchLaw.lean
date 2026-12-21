/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPhysicalSwitch
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder

public section

open Set MeasureTheory
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open N6 N21

private theorem ae_rootJumpPowerSum_ne_top {E : Type} [MeasurableSpace E]
    {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    ∀ᵐ p ∂reassembledTilt hξ α x hq hneg,
      jumpPowerSum (cellProcess α x.1 (ξ (p.1 [])) (ζ (p.1 []))) q ⊤ ≠ ⊤ := by
  let M := Measure.infinitePi (fun _ : Ulam => μ)
  let Y (w : Ulam → E) (u : Ulam) := ξ (w u)
  let L (w : Ulam → E) (u : Ulam) := ζ (w u)
  let h := isCellDriving_iidTree hξ
  let X (w : Ulam → E) := cellProcess α x.1 (ξ (w [])) (ζ (w []))
  let S := {w | jumpPowerSum (X w) q ⊤ = ⊤}
  have hnull : M S = 0 := by
    simpa only [ae_iff, not_not] using (ae_cell_jumpPowerSum_ne_top h hq hneg α x.1).mono
      (fun w hw => show jumpPowerSum (X w) q ⊤ ≠ ⊤ from hw [])
  have hm : Measurable[genFiltration α x.1 Y L 0] (fun w => jumpPowerSum (X w) q ⊤) :=
    @N28.measurable_jumpPowerSum_of_cell_history _ (genFiltration α x.1 Y L 0) α X
      (fun t => show Measurable[genFiltration α x.1 Y L 0] (fun w => cell α x.1 (Y w) (L w) [] t)
        from measurable_cell_eval_generation (by simp) t)
      (fun w => ⟨x.1, ξ (w []), ζ (w []), hξ.cadlag (w []), rfl⟩) q
  exact N28.ae_tilted_of_ae_generation h (isTiltedLaw_reassembledTilt hξ α x hq hneg)
    (hm (measurableSet_singleton ⊤)) hnull

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ)

local notation "M" => (Measure.infinitePi fun _ : Ulam => μ)
local notation "Y" => (fun (W : Ulam → E) u => ξ (W u))
local notation "L" => (fun (W : Ulam → E) u => ζ (W u))
local notation "da" => (drivingArray (isCellDriving_iidTree hξ))

set_option maxHeartbeats 1000000 in
/-- The conditional physical law at each live root cut, with the
restart masses and physical stop read from the same stopped history. -/
theorem exists_taggedPhysicalSwitch_cut_law (D₀ : DrivingArray) {α q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    ∃ G : TaggedCells → TaggedPhysicalSwitch, Measurable G ∧
      ∀ (e : ℕ → JumpCutIndex) (n : ℕ) {F : TaggedPhysicalSwitch → ℝ≥0∞}, Measurable F →
      let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
      let H (w : Ulam → E) := jumpCutHistory (e n) (da w []).1
      let U := {w : Ulam → E | firstLiveJump e n (da w [])}
      let M' := (M).map da
      (∫⁻ p in taggedRootCutEvent hξ α x.1 e n, F (G (observe α x.1 Y L p))
        ∂reassembledTilt hξ α x hq hneg) =
        (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ H, switchBirthWeight α q x.2 H *
          (∫⁻ (p : OrdinarySwitchRows × TaggedTree E), F (physicalSwitchOfRows α x.2 H p.1.1 (da p.2.1, p.2.2))
            ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
          ∂(((M).restrict U).map H) := by
  obtain ⟨G, hG, hGe⟩ := exists_taggedPhysicalSwitch_observation α
  refine ⟨G, hG, ?_⟩
  intro e n F hF T H U M'
  let Q := reassembledTilt hξ α x hq hneg
  let V := taggedRootCutEvent hξ α x.1 e n
  let J (p : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E) :=
    F (physicalSwitchOfRows α x.2 p.1.1 p.1.2.1 (da p.2.1, p.2.2))
  let I := ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E
  let A (p : I) := (p.1.1, p.1.2.1, (da p.2.1, p.2.2))
  have hd : Measurable (fun p : I => da p.2.1) :=
    (measurable_drivingArray (isCellDriving_iidTree hξ)).comp measurable_snd.fst
  have hA : Measurable A :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (hd.prodMk measurable_snd.snd))
  have hm := measurable_physicalSwitchOfRows α x.2
  have hJ : Measurable J := hF.comp (hm.comp hA)
  have hactive (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray)
      (h : ∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) (p : TaggedTree E) :
      J ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        J ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p) := by
    have hm : drivingCells α (switchMass x.1 H) (switchTrees R D).1 =
        drivingCells α (switchMass x.1 H) (switchTrees R D').1 :=
      funext (T68R.cell_assembleDrivers_congr R fun j hj => h (.late j) hj)
    simp only [J, physicalSwitchOfRows, hm]
  have hobs : ∀ᵐ p ∂Q.restrict V,
      F (G (observe α x.1 Y L p)) = J (taggedRootCutData hξ α x.2 D₀ (e n) p) := by
    filter_upwards [ae_restrict_of_ae (ae_rootJumpPowerSum_ne_top hξ x hq hneg),
      ae_restrict_mem (measurableSet_taggedRootCutEvent hξ α x.1 e n)] with p hf hp
    have he := hGe x.2 hq.1 D₀ (e n) (da p.1) p.2 hp.1.2 hf hp.2
    exact congrArg F he
  rw [lintegral_congr_ae hobs]
  exact lintegral_taggedRootCut_reassembledTilt hξ D₀ x hq hneg e n hJ hactive

/-- Summing over the first live cut makes the physical switch law
independent of the driving realization. The formula applies both at
the upper-root tilt and at the lower-root genealogical tilt. -/
theorem exists_taggedPhysicalSwitch_tilted_law (D₀ : DrivingArray) {α q : ℝ}
    (x : PositiveMass) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) :
    ∃ G : TaggedCells → TaggedPhysicalSwitch, Measurable G ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ' : Measure Ω}
        {ξ' : Ω → Ulam → Path} {ζ' : Ω → Ulam → ℝ≥0∞}
        {P : Measure (Ω × (ℕ → ℕ))} (_h : IsCellDriving c ξ' ζ' μ')
        (_hP : IsTiltedLaw α x.1 ξ' ζ' μ' q P)
        {F : TaggedPhysicalSwitch → ℝ≥0∞}, Measurable F →
      let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
      let H (n : ℕ) (w : Ulam → E) := jumpCutHistory (e n) (da w []).1
      let U (n : ℕ) := {w : Ulam → E | firstLiveJump e n (da w [])}
      let M' := (M).map da
      (∫⁻ p, F (G (observe α x.1 ξ' ζ' p)) ∂P) =
        ∑' n, (ENNReal.ofReal (x.1 ^ q))⁻¹ *
          ∫⁻ H, switchBirthWeight α q x.2 H *
            (∫⁻ (p : OrdinarySwitchRows × TaggedTree E), F (physicalSwitchOfRows α x.2 H p.1.1 (da p.2.1, p.2.2))
              ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
            ∂(((M).restrict (U n)).map (H n)) := by
  obtain ⟨G, hG, hcut⟩ := exists_taggedPhysicalSwitch_cut_law hξ D₀ x hq hneg
  refine ⟨G, hG, ?_⟩
  intro Ω _ μ' ξ' ζ' P h hP F hF T H U M'
  let Q := reassembledTilt hξ α x hq hneg
  let h₀ := isCellDriving_iidTree hξ
  let hQ := isTiltedLaw_reassembledTilt hξ α x hq hneg
  let V := taggedRootCutEvent hξ α x.1 e
  have hm (n : ℕ) : MeasurableSet (V n) := measurableSet_taggedRootCutEvent hξ α x.1 e n
  have hfun (p : TaggedTree E) (hp : negJumpTime (motherPath α x.1 (da p.1 [])) (p.2 0) ≠ ⊤) :
      ∃! n, p ∈ V n := by
    obtain ⟨n, hn, hu⟩ := existsUnique_firstLiveJump_of_rank x.2 e he (da p.1 []) hp
    exact ⟨n, ⟨hn.1, hn.2.symm⟩, fun k hk => hu k ⟨hk.1, hk.2.symm⟩⟩
  have hdis : Pairwise (Function.onFun Disjoint V) := by
    intro n k hne
    refine disjoint_left.2 fun p hp hk => hne ?_
    have hf : negJumpTime (motherPath α x.1 (da p.1 [])) (p.2 0) ≠ ⊤ :=
      hp.2.trans_ne ENNReal.coe_ne_top
    obtain ⟨r, _, hu⟩ := hfun p hf
    exact (hu n hp).trans (hu k hk).symm
  have hall : ∀ᵐ p ∂Q, p ∈ ⋃ n, V n := by
    filter_upwards [ae_leafAncestor_birthTime_ne_top h₀ hQ] with p hp
    have hf := hp 1
    rw [show leafAncestor p.2 1 = [p.2 0] by simp [leafAncestor],
      birthTime, birthTime, zero_add] at hf
    obtain ⟨n, hn, _⟩ := hfun p hf
    exact mem_iUnion.mpr ⟨n, hn⟩
  have htransfer := map_taggedCells_eq_of_isCellDriving x.2 hq hneg h h₀ hP hQ
  have hlaw : (∫⁻ p, (F ∘ G) (observe α x.1 ξ' ζ' p) ∂P) =
      ∫⁻ p, (F ∘ G) (observe α x.1 Y L p) ∂Q := by
    rw [← lintegral_map (hF.comp hG) (measurable_observe h α x.1), htransfer,
      lintegral_map (hF.comp hG) (measurable_observe h₀ α x.1)]
  have heq : Q.restrict (⋃ n, V n) = Q := Measure.restrict_eq_self_of_ae_mem hall
  change (∫⁻ p, (F ∘ G) (observe α x.1 ξ' ζ' p) ∂P) = _
  rw [hlaw, ← heq, lintegral_iUnion hm hdis]
  exact tsum_congr fun n => hcut e n hF

end GrowthFragmentationMartingales.T68W
