/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.PopulationAssembly
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessCutRanks
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.TailAtomless (matchingRank matchingRank_spec measurable_matchingRank)

namespace GrowthFragmentationMartingales.N6

/-- All population observations through the physical cut. -/
@[expose] noncomputable def enrichedPast {Ω : Type*} (α x : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) (w : Ω) (s : Iic t) : Measure (ℝ × ℕ) :=
  enrichedPop α x (ξ w) (ζ w) s

theorem enrichedFiltration_eq_comap_past {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (t : ℝ≥0) :
    enrichedFiltration α x ξ ζ t = MeasurableSpace.comap (enrichedPast α x ξ ζ t) inferInstance := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    let u : Iic t := ⟨s, hs⟩
    change MeasurableSpace.comap ((fun X : Iic t → Measure (ℝ × ℕ) => X u) ∘
      enrichedPast α x ξ ζ t) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le
  · change MeasurableSpace.comap _ (⨆ s : Iic t,
      MeasurableSpace.comap (fun X : Iic t → Measure (ℝ × ℕ) => X s) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le s.1 (le_iSup_of_le s.2 le_rfl)

/-- Mother path associated with one killed driver. -/
@[expose] noncomputable def motherPath (α x : ℝ) (d : KilledDriver) : Path :=
  cellProcess α x d.1.1 d.2

theorem measurable_motherEval (α x : ℝ) (s : ℝ≥0) :
    Measurable (fun d => motherPath α x d s) :=
  measurable_cellProcess_eval measurable_const measurable_fst measurable_snd measurable_const α

/-- On the live set the stopped mother is càdlàg and determined by the observed
history alone. The value outside that set is the zero path. -/
noncomputable def stoppedMother {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) : DLoc :=
  open Classical in
  if h : 0 < motherPath α x d t then
    ⟨fun s => motherPath α x d (min s t), N5.isCadlag_cellProcess_stop d.1.2 hx h⟩
  else ⟨0, IsCadlag.const⟩

theorem stoppedMother_val {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) (s : ℝ≥0) :
    (stoppedMother (α := α) hx t d).1 s = if 0 < motherPath α x d t then motherPath α x d (min s t) else 0 := by
  classical
  by_cases h : 0 < motherPath α x d t <;> simp [stoppedMother, h]

theorem measurable_stoppedMother_past {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (Iic t → ℝ)).comap
      (fun d (s : Iic t) => motherPath α x d s)] (stoppedMother (α := α) hx t) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ s : ℝ≥0, MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro s
  rw [MeasurableSpace.comap_comp]
  let r : Iic t := ⟨t, le_rfl⟩
  let u : Iic t := ⟨min s t, min_le_right _ _⟩
  have he : DLoc.eval s ∘ stoppedMother (α := α) hx t =
      (fun Y : Iic t → ℝ => if 0 < Y r then Y u else 0) ∘ (fun d (a : Iic t) => motherPath α x d a) := by
    funext d
    exact stoppedMother_val (α := α) hx t d s
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono ((measurable_pi_apply u).ite
    (measurableSet_lt measurable_const (measurable_pi_apply r)) measurable_const).comap_le

theorem measurable_stoppedMother {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    Measurable (stoppedMother (α := α) hx t) :=
  (measurable_stoppedMother_past (α := α) hx t).mono
    (Measurable.of_eval (fun s : Iic t => measurable_motherEval α x s)).comap_le le_rfl

noncomputable def birthCode (b : ℝ≥0∞) : ℝ≥0 :=
  if b = ⊤ then 0 else b.toNNReal + 1

theorem measurable_birthCode : Measurable birthCode :=
  measurable_const.ite (measurableSet_singleton ⊤) (ENNReal.measurable_toNNReal.add_const 1)

theorem birthCode_injective : Function.Injective birthCode := by
  intro b c h
  by_cases hb : b = ⊤ <;> by_cases hc : c = ⊤
  · exact hb.trans hc.symm
  · simp only [birthCode, hb, ite_true, hc, ite_false] at h
    exact ((by positivity : 0 < c.toNNReal + 1).ne' h.symm).elim
  · simp only [birthCode, hb, ite_false, hc, ite_true] at h
    exact ((by positivity : 0 < b.toNNReal + 1).ne' h).elim
  · rw [birthCode, ite_eq_right hb, birthCode, ite_eq_right hc] at h
    rw [← ENNReal.coe_toNNReal hb, ← ENNReal.coe_toNNReal hc, add_right_cancel h]

noncomputable def pastRank {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) (j : ℕ) : ℕ :=
  matchingRank (fun k => birthCode (negJumpTime (motherPath α x d) k))
    (birthCode (negJumpTime (stoppedMother (α := α) hx t d).1 j))

theorem measurable_pastRank {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (j : ℕ) :
    Measurable (fun d => pastRank (α := α) hx t d j) :=
  measurable_matchingRank (fun k => measurable_birthCode.comp
    (measurable_ranked_cellProcess (x := fun _ => x) measurable_const measurable_fst measurable_snd α k).1)
    (measurable_birthCode.comp ((measurable_rankedNegJump_dloc j).1.comp (measurable_stoppedMother (α := α) hx t)))

@[expose] def pastRankSelected {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) (j : ℕ) : Prop :=
  negJumpTime (stoppedMother (α := α) hx t d).1 j ≠ ⊤ ∧
    ∃ k, negJumpTime (motherPath α x d) k = negJumpTime (stoppedMother (α := α) hx t d).1 j

theorem measurableSet_pastRankSelected {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (j : ℕ) :
    MeasurableSet {d | pastRankSelected (α := α) hx t d j} := by
  have hm := (measurable_rankedNegJump_dloc j).1.comp (measurable_stoppedMother (α := α) hx t)
  have hmatch (k : ℕ) : MeasurableSet {d | negJumpTime (motherPath α x d) k =
      negJumpTime (stoppedMother (α := α) hx t d).1 j} :=
    measurableSet_eq_fun
      (measurable_ranked_cellProcess (x := fun _ => x) measurable_const measurable_fst measurable_snd α k).1 hm
  have hex : MeasurableSet {d | ∃ k, negJumpTime (motherPath α x d) k =
      negJumpTime (stoppedMother (α := α) hx t d).1 j} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hmatch
  exact (measurableSet_eq_fun hm measurable_const).compl.inter hex

theorem pastRank_spec {α x : ℝ} {hx : 0 < x} {t : ℝ≥0} {d : KilledDriver} {j : ℕ}
    (hj : pastRankSelected (α := α) hx t d j) :
    negJumpTime (motherPath α x d) (pastRank (α := α) hx t d j) = negJumpTime (stoppedMother (α := α) hx t d).1 j :=
  birthCode_injective (matchingRank_spec (by obtain ⟨k, hk⟩ := hj.2; exact ⟨k, congrArg birthCode hk⟩))

theorem rank_eq_of_time_eq {f : Path} {i j : ℕ} (ht : negJumpTime f i ≠ ⊤)
    (he : negJumpTime f i = negJumpTime f j) : i = j := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp ht
  obtain ⟨r, hr⟩ := negJumpTime_ne_top_iff.mp (he ▸ ht)
  rw [negJumpTime_of_rank hs, negJumpTime_of_rank hr, ENNReal.coe_inj] at he
  have hcard := hs.2
  rw [he] at hcard
  exact Nat.cast_inj.mp (hcard.symm.trans hr.2)

theorem pastRank_injOn {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) (d : KilledDriver) :
    InjOn (pastRank (α := α) hx t d) {j | pastRankSelected (α := α) hx t d j} := by
  intro i hi j hj h
  apply rank_eq_of_time_eq hi.1
  rw [← pastRank_spec hi, ← pastRank_spec hj, h]

private noncomputable def assemblePast (α : ℝ) (t : ℝ≥0) (f : Path) (D : ℕ → DrivingArray)
    (s : Iic t) : Measure (ℝ × ℕ) :=
  assemblePopulation α (negJumpTime f) (negJumpSize f) D (f s) s

private theorem measurable_assemblePast_dloc (α : ℝ) (t : ℝ≥0) :
    Measurable (fun p : DLoc × (ℕ → DrivingArray) => assemblePast α t p.1.1 p.2) :=
  Measurable.of_eval fun s => measurable_assemblePopulation
    (fun j => (measurable_rankedNegJump_dloc j).1.comp measurable_fst)
    (fun j => (measurable_rankedNegJump_dloc j).2.comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd)
    ((DLoc.measurable_eval s).comp measurable_fst) measurable_const α

private theorem measurable_assemblePast_daughters (α : ℝ) (t : ℝ≥0) (f : DLoc) :
    Measurable (assemblePast α t f.1) :=
  Measurable.of_eval fun s => measurable_assemblePopulation
    (b := fun (_ : ℕ → DrivingArray) => negJumpTime f.1)
    (z := fun _ => negJumpSize f.1) (r := fun _ => f.1 s) (s := fun _ => (s : ℝ≥0))
    (fun _ => measurable_const) (fun _ => measurable_const) (fun j => measurable_pi_apply j)
    measurable_const measurable_const α

private theorem measurable_assemblePast_mother (α x : ℝ) (t : ℝ≥0) :
    Measurable (fun p : KilledDriver × (ℕ → DrivingArray) =>
      assemblePast α t (motherPath α x p.1) p.2) :=
  Measurable.of_eval fun s => measurable_assemblePopulation
    (fun j => (measurable_ranked_cellProcess (x := fun _ => x)
      measurable_const measurable_fst measurable_snd α j).1.comp measurable_fst)
    (fun j => (measurable_ranked_cellProcess (x := fun _ => x)
      measurable_const measurable_fst measurable_snd α j).2.comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd)
    ((measurable_motherEval α x s).comp measurable_fst) measurable_const α

private theorem assemblePast_eq_reindexed {α x : ℝ} (hx : 0 < x) {t : ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (d : KilledDriver) (hlive : 0 < motherPath α x d t)
    (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) (D₀ : DrivingArray) :
    assemblePast α t (motherPath α x d) D =
      assemblePast α t (stoppedMother (α := α) hx t d).1
        (fun j => open Classical in if pastRankSelected (α := α) hx t d j then D (pastRank (α := α) hx t d j) else D₀) := by
  classical
  have hg : (stoppedMother (α := α) hx t d).1 = fun s => motherPath α x d (min s t) := by
    funext s
    rw [stoppedMother_val, ite_eq_left hlive]
  have hcad : IsCadlag (fun s => motherPath α x d (min s t)) := hg ▸ (stoppedMother (α := α) hx t d).2
  let f := motherPath α x d
  let g := (stoppedMother (α := α) hx t d).1
  let Match (g : Path) := ∃ e : {j : ℕ // negJumpTime g j ≠ ⊤} ≃ {j : ℕ // negJumpTime f j ≤ (t : ℝ≥0∞)},
      ∀ j, negJumpTime f (e j) = negJumpTime g j ∧ negJumpSize f (e j) = negJumpSize g j
  have hmatch : Match g := Eq.mpr (congrArg Match hg) (exists_equiv_prefix_ranks hq hfin hcad)
  obtain ⟨e, he⟩ := hmatch
  funext s
  unfold assemblePast
  rw [stoppedMother_val, ite_eq_left hlive,
    show min (s : ℝ≥0) t = (s : ℝ≥0) from min_eq_left (show (s : ℝ≥0) ≤ t from s.2)]
  refine assemblePopulation_congr_prefix s.2 e (fun j => (he j).1) (fun j => (he j).2) ?_
  intro j
  have hj : pastRankSelected (α := α) hx t d j := ⟨j.2, e j, (he j).1⟩
  have hp := pastRank_spec hj
  rw [← (he j).1] at hp
  have ht := ne_top_of_le_ne_top ENNReal.coe_ne_top (e j).2
  rw [ite_eq_left hj, rank_eq_of_time_eq ht hp.symm]

private theorem assemblePast_mask {α x : ℝ} (hx : 0 < x) {t : ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (d : KilledDriver) (hlive : 0 < motherPath α x d t)
    (hfin : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (D : ℕ → DrivingArray) (D₀ : DrivingArray) :
    assemblePast α t (stoppedMother (α := α) hx t d).1
      (fun j => open Classical in if pastRankSelected (α := α) hx t d j then D j else D₀) =
      assemblePast α t (stoppedMother (α := α) hx t d).1 D := by
  classical
  have hg : (stoppedMother (α := α) hx t d).1 = fun s => motherPath α x d (min s t) := by
    funext s
    rw [stoppedMother_val, ite_eq_left hlive]
  have hcad : IsCadlag (fun s => motherPath α x d (min s t)) := hg ▸ (stoppedMother (α := α) hx t d).2
  obtain ⟨e, he⟩ := exists_equiv_prefix_ranks hq hfin hcad
  let g := (stoppedMother (α := α) hx t d).1
  have hm (j : ℕ) (hj : negJumpTime g j ≠ ⊤) : pastRankSelected (α := α) hx t d j := by
    let j' : {k : ℕ // negJumpTime (fun s => motherPath α x d (min s t)) k ≠ ⊤} :=
      ⟨j, hg ▸ hj⟩
    refine ⟨hj, e j', ?_⟩
    exact (he j').1.trans (congrArg (fun f => negJumpTime f j) hg).symm
  funext s
  change assemblePopulation α (negJumpTime g) (negJumpSize g) _ _ _ = _
  simp only [assemblePast, assemblePopulation]
  congr 1
  apply Measure.sum_congr
  intro j
  by_cases hj : negJumpTime g j = ⊤
  · change daughterContribution α (negJumpTime g j) (negJumpSize g j) _
        (s : ℝ≥0) = daughterContribution α (negJumpTime g j) (negJumpSize g j) (D j) s
    simp [daughterContribution, hj, ENNReal.coe_ne_top]
  · rw [ite_eq_left (hm j hj)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

set_option maxHeartbeats 600000 in
/-- For any observation of the full enriched past on the event that the mother
is living, integration against a test of the mother driver uses a weight
measurable in the mother's own history. In particular, the observation gives
no additional information about her future once her past is given. -/
theorem exists_enrichedPast_weight (hξ : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0)
    {B : Set (Iic t → Measure (ℝ × ℕ))} (hB : MeasurableSet B) :
    let R (w : Ω) := drivingArray hξ w []
    let Y (w : Ω) (s : Iic t) := motherPath α x (R w) s
    let E := {w | 0 < motherPath α x (R w) t}
    ∃ K : (Iic t → ℝ) → ℝ≥0∞, Measurable K ∧
      ∀ H : KilledDriver → ℝ≥0∞, Measurable H →
        ∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B ∩ E, H (R w) ∂μ =
          ∫⁻ w in E, H (R w) * K (Y w) ∂μ := by
  classical
  let := (hξ.isDriver []).isProbabilityMeasure
  let R (w : Ω) := drivingArray hξ w []
  let Y (d : KilledDriver) (s : Iic t) := motherPath α x d s
  let E := {w | 0 < motherPath α x (R w) t}
  let W (w : Ω) := (R w, fun (j : ℕ) (u : Ulam) => drivingArray hξ w (u ++ [j]))
  let Q := μ.map R
  let ν := μ.map (drivingArray hξ)
  let N := Measure.infinitePi fun _ : ℕ => ν
  let Γ := Q.prod N
  let D₀ : DrivingArray := fun _ => (⟨0, IsCadlag.const⟩, 0)
  let T (p : KilledDriver × (ℕ → DrivingArray)) :=
    (p.1, fun j => if pastRankSelected (α := α) hx t p.1 j then p.2 (pastRank (α := α) hx t p.1 j) else D₀)
  let U (p : KilledDriver × (ℕ → DrivingArray)) :=
    (p.1, fun j => if pastRankSelected (α := α) hx t p.1 j then p.2 j else D₀)
  have hR : Measurable R := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hW : Measurable W := hR.prodMk (measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp
      (measurable_drivingArray hξ))
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).2 inferInstance
  have hΓ : μ.map W = Γ := map_root_daughterArrays hξ
  have hTU : Γ.map T = Γ.map U := map_prod_select_masked Q ν
    (pastRank (α := α) hx t) (measurable_pastRank hx t)
    (pastRankSelected (α := α) hx t) (measurableSet_pastRankSelected hx t) (pastRank_injOn hx t) D₀
  have hT : Measurable T := by
    have hh : Measurable (fun p : (ℕ → DrivingArray) × ℕ => p.1 p.2) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply j
    exact measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
      (hh.comp (measurable_snd.prodMk ((measurable_pastRank (α := α) hx t j).comp measurable_fst))).ite
        (measurable_fst (measurableSet_pastRankSelected (α := α) hx t j)) measurable_const)
  have hU : Measurable U := measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply j).comp measurable_snd).ite
      (measurable_fst (measurableSet_pastRankSelected (α := α) hx t j)) measurable_const)
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((measurable_motherEval α x t).comp hR)
  have hPast : Measurable (enrichedPast α x ξ ζ t) :=
    Measurable.of_eval fun s => (measurable_enrichedPop hξ α x).eval (a := (s : ℝ≥0))
  have hfin : ∀ᵐ p ∂Γ, jumpPowerSum (motherPath α x p.1) q ⊤ ≠ ⊤ := by
    have hm : Measurable (fun d => jumpPowerSum (motherPath α x d) q ⊤) := by
      have he (d : KilledDriver) : jumpPowerSum (motherPath α x d) q ⊤ =
          ENNReal.ofReal (x ^ q) * N5.driverJumpPowerSum q d.1.1 d.2 ⊤ :=
        N5.jumpPowerSum_top_eq_driver d.1.2 hx q
      simp only [he]
      exact measurable_const.mul ((N5.measurable_driverJumpPowerSum q ⊤).comp measurable_swap)
    have hset : MeasurableSet {p : KilledDriver × (ℕ → DrivingArray) |
        jumpPowerSum (motherPath α x p.1) q ⊤ ≠ ⊤} :=
      (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).compl
    rw [← hΓ, ae_map_iff hW.aemeasurable hset]
    filter_upwards [ae_cell_jumpPowerSum_ne_top hξ hq hneg α x] with w hw
    exact hw []
  let k₀ (f : DLoc) := ∫⁻ D, B.indicator (fun _ => (1 : ℝ≥0∞)) (assemblePast α t f.1 D) ∂N
  have hk₀ : Measurable k₀ :=
    ((measurable_const.indicator hB).comp (measurable_assemblePast_dloc α t)).lintegral_prod_right'
  have hk : Measurable[(inferInstance : MeasurableSpace (Iic t → ℝ)).comap Y]
      (k₀ ∘ stoppedMother (α := α) hx t) := hk₀.comp (measurable_stoppedMother_past hx t)
  obtain ⟨K, hK, hK_eq⟩ := hk.exists_eq_measurable_comp
  refine ⟨K, hK, fun H hH => ?_⟩
  let F (p : KilledDriver × (ℕ → DrivingArray)) :=
    if 0 < motherPath α x p.1 t ∧ assemblePast α t (motherPath α x p.1) p.2 ∈ B then H p.1 else 0
  let G (p : KilledDriver × (ℕ → DrivingArray)) :=
    if 0 < motherPath α x p.1 t ∧ assemblePast α t (stoppedMother (α := α) hx t p.1).1 p.2 ∈ B
    then H p.1 else 0
  have hp : Measurable (fun p : KilledDriver × (ℕ → DrivingArray) =>
      (stoppedMother (α := α) hx t p.1, p.2)) :=
    ((measurable_stoppedMother hx t).comp measurable_fst).prodMk measurable_snd
  have hlp : MeasurableSet {p : KilledDriver × (ℕ → DrivingArray) | 0 < motherPath α x p.1 t} :=
    measurableSet_lt measurable_const ((measurable_motherEval α x t).comp measurable_fst)
  have hF : Measurable F := (hH.comp measurable_fst).ite
    (hlp.inter ((measurable_assemblePast_mother α x t) hB)) measurable_const
  have hG : Measurable G := (hH.comp measurable_fst).ite
    (hlp.inter (((measurable_assemblePast_dloc α t).comp hp) hB)) measurable_const
  have hFT : F =ᵐ[Γ] G ∘ T := by
    filter_upwards [hfin] with p hf
    by_cases hlive : 0 < motherPath α x p.1 t
    · simp only [F, G, T, Function.comp_apply,
        assemblePast_eq_reindexed hx hq.1 p.1 hlive hf p.2 D₀]
    · simp [F, G, T, hlive]
  have hGU : G ∘ U =ᵐ[Γ] G := by
    filter_upwards [hfin] with p hf
    by_cases hlive : 0 < motherPath α x p.1 t
    · simp only [G, U, Function.comp_apply,
        assemblePast_mask hx hq.1 p.1 hlive hf p.2 D₀]
    · simp [G, U, hlive]
  change (∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B ∩ E, H (R w) ∂μ) =
    ∫⁻ w in E, H (R w) * K (Y (R w)) ∂μ
  calc
    _ = ∫⁻ w, F (W w) ∂μ := by
      rw [← lintegral_indicator ((hPast hB).inter hE)]
      apply lintegral_congr
      intro w
      have hh : assemblePast α t (motherPath α x (R w)) (W w).2 = enrichedPast α x ξ ζ t w := by
        funext s
        exact (enrichedPop_eq_assemblePopulation α x (drivingArray hξ w) s).symm
      by_cases hw : 0 < motherPath α x (R w) t <;>
        simp [F, W, ← hh, E, hw, Set.indicator, and_comm]
    _ = ∫⁻ p, F p ∂Γ := by rw [← hΓ, lintegral_map hF hW]
    _ = ∫⁻ p, G p ∂Γ := by
      rw [lintegral_congr_ae hFT]
      change (∫⁻ p, G (T p) ∂Γ) = _
      rw [← lintegral_map hG hT, hTU, lintegral_map hG hU]
      exact lintegral_congr_ae hGU
    _ = ∫⁻ d, if 0 < motherPath α x d t then H d * K (Y d) else 0 ∂Q := by
      change (∫⁻ p, G p ∂Q.prod N) = _
      rw [lintegral_prod _ hG.aemeasurable]
      apply lintegral_congr
      intro d
      have he := congrFun hK_eq d
      change k₀ (stoppedMother (α := α) hx t d) = K (Y d) at he
      by_cases hd : 0 < motherPath α x d t
      · rw [ite_eq_left hd, ← he]
        unfold k₀
        let f := stoppedMother (α := α) hx t d
        have hI : Measurable (fun D : ℕ → DrivingArray => B.indicator (fun _ => (1 : ℝ≥0∞))
            (assemblePast α t f.1 D)) :=
          (measurable_const.indicator hB).comp (measurable_assemblePast_daughters α t f)
        change (∫⁻ D, G (d, D) ∂N) = H d *
          ∫⁻ D, B.indicator (fun _ => (1 : ℝ≥0∞)) (assemblePast α t f.1 D) ∂N
        rw [← lintegral_const_mul _ hI]
        apply lintegral_congr
        intro D
        change (if 0 < motherPath α x d t ∧ assemblePast α t f.1 D ∈ B then H d else 0) =
          H d * B.indicator (fun _ => (1 : ℝ≥0∞)) (assemblePast α t f.1 D)
        by_cases hB' : assemblePast α t f.1 D ∈ B <;> simp [hd, hB', Set.indicator]
      · simp [G, hd]
    _ = _ := by
      have hY : Measurable Y := Measurable.of_eval fun s : Iic t => measurable_motherEval α x s
      have hK' : Measurable (fun d => if 0 < motherPath α x d t then H d * K (Y d) else 0) :=
        (hH.mul (hK.comp hY)).ite
          (measurableSet_lt measurable_const (measurable_motherEval α x t)) measurable_const
      change (∫⁻ d, (if 0 < motherPath α x d t then H d * K (Y d) else 0) ∂(μ.map R)) = _
      rw [lintegral_map hK' hR, ← lintegral_indicator hE]
      rfl

end GrowthFragmentationMartingales.N6
