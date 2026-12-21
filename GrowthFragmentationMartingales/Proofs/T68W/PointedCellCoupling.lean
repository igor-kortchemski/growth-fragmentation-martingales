/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedParentCoupling
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinarySwitchLaw
public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema

public section

open Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R N6 N21

/-- Adjoin the canonical raw tilted tree to an existing pointed coupling.
All physical age paths and the marked leaf agree on the enlarged space. -/
theorem exists_reassembledTilt_coupling_of_isAreaTiltedLaw
    {E Ω W : Type} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {ν : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (h : IsCellDriving c Y L ν)
    {α q wp : ℝ} (x : PositiveMass)
    (had : c.IsAdmissible wp) (hlo : c.IsLowerRoot q wp)
    {Ar : Ω → Measure (ℕ → ℕ)} (hAr : ∀ᵐ w ∂ν, IsAreaMeasure α x.1 (Y w) (L w) q (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw x.1 ν q Ar P)
    {ρ : Measure W} [IsProbabilityMeasure ρ]
    {B : W → Ω × (ℕ → ℕ)} (hB : MeasurePreserving B ρ P) :
    let hq : c.IsRoot q := ⟨hlo.1.le, hlo.2.2.1⟩
    ∃ R : Measure (W × TaggedTree E), IsProbabilityMeasure R ∧
      MeasurePreserving Prod.fst R ρ ∧ MeasurePreserving Prod.snd R (reassembledTilt hξ α x hq had.1) ∧
      ∀ᵐ p ∂R, observe α x.1 Y L (B p.1) =
        observe α x.1 (fun (w : Ulam → E) u => ξ (w u)) (fun w u => ζ (w u)) p.2 := by
  intro hq
  let T := reassembledTilt hξ α x hq had.1
  let h' := isCellDriving_iidTree hξ
  let Y' (w : Ulam → E) u := ξ (w u)
  let L' (w : Ulam → E) u := ζ (w u)
  let : IsProbabilityMeasure T := isProbabilityMeasure_of_isTiltedLaw h' x.2 hq had.1
    (isTiltedLaw_reassembledTilt hξ α x hq had.1)
  let RObs (p : TaggedCells) := ((fun (u : Ulam) (r : ℚ) => p.1 u (Real.toNNReal r)),p.2)
  have hObsEval (u : Ulam) (r : ℚ) : Measurable (fun p : TaggedCells => p.1 u (Real.toNNReal r)) :=
    (measurable_pi_apply (Real.toNNReal r)).comp ((measurable_pi_apply u).comp measurable_fst)
  have hObs : Measurable RObs :=
    (Measurable.of_eval fun u => Measurable.of_eval (hObsEval u)).prodMk measurable_snd
  let X (w : W) := RObs (observe α x.1 Y L (B w))
  let Z (w : TaggedTree E) := RObs (observe α x.1 Y' L' w)
  have hX : Measurable X := hObs.comp ((measurable_observe h α x.1).comp hB.measurable)
  have hZ : Measurable Z := hObs.comp (measurable_observe h' α x.1)
  have hEq : ρ.map X = T.map Z := by
    change ρ.map (RObs ∘ (observe α x.1 Y L ∘ B)) = T.map (RObs ∘ observe α x.1 Y' L')
    rw [← Measure.map_map hObs ((measurable_observe h α x.1).comp hB.measurable),
      ← Measure.map_map (measurable_observe h α x.1) hB.measurable,hB.map_eq,
      map_observe_eq_reassembled_of_isAreaTiltedLaw hξ h x had hlo hAr hP,
      Measure.map_map hObs (measurable_observe h' α x.1)]
  have hdiag : MeasurableSet {p : ((Ulam → ℚ → ℝ) × (ℕ → ℕ)) × TaggedTree E | p.1 = Z p.2} := by
    have hh : {p : ((Ulam → ℚ → ℝ) × (ℕ → ℕ)) × TaggedTree E | p.1 = Z p.2} =
        (⋂ u : Ulam, ⋂ r : ℚ, {p | p.1.1 u r = (Z p.2).1 u r}) ∩
          ⋂ j : ℕ, {p | p.1.2 j = (Z p.2).2 j} := by
      ext p
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,Prod.ext_iff,funext_iff]
    rw [hh]
    exact (MeasurableSet.iInter fun u => MeasurableSet.iInter fun r => measurableSet_eq_fun
      ((measurable_pi_apply r).comp ((measurable_pi_apply u).comp measurable_fst.fst))
      ((measurable_pi_apply r).comp ((measurable_pi_apply u).comp (hZ.comp measurable_snd).fst))).inter
      (MeasurableSet.iInter fun j => measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst.snd)
        ((measurable_pi_apply j).comp (hZ.comp measurable_snd).snd))
  obtain ⟨R,hR,hfst,hsnd,he⟩ := exists_parent_coupling_of_map_eq hX hZ hdiag hEq
  refine ⟨R,hR,hfst,hsnd,?_⟩
  filter_upwards [he] with p hp
  apply Prod.ext
  · funext u
    exact eq_of_eval_rat_eq_of_rightContinuous
      (N28.isRightContinuous_cell_all (fun u => (h.isDriver u).cadlag _) u)
      (N28.isRightContinuous_cell_all (fun _ => hξ.cadlag _) u)
      (congrFun (congrFun (congrArg Prod.fst hp) u))
  · have hleaf : (X p.1).2 = (Z p.2).2 := congrArg Prod.snd hp
    exact hleaf

/-- Physical birth times, retained births, and tagged mass are recovered
from the age paths on the coupling. -/
theorem equal_cell_observations_of_age_paths
    {α x b : ℝ} {Y Y' : Ulam → Path} {L L' : Ulam → ℝ≥0∞}
    {leaf : ℕ → ℕ} (hY : ∀ u, IsCadlag (Y u)) (hY' : ∀ u, IsCadlag (Y' u))
    (hf : ∀ n, birthTime α x Y L (leafAncestor leaf n) ≠ ⊤)
    (he : cell α x Y L = cell α x Y' L') :
    (∀ u, birthTime α x Y L u = birthTime α x Y' L' u) ∧
    cellAt α x Y L = cellAt α x Y' L' ∧
    (∀ t, retainedBirths α x b Y L t = retainedBirths α x b Y' L' t) ∧
    taggedPath α x Y L leaf = taggedPath α x Y' L' leaf := by
  have hB (u : Ulam) : birthTime α x Y L u = birthTime α x Y' L' u := by
    induction u with
    | nil => rfl
    | cons j u ih => rw [birthTime,birthTime,ih,he]
  have hA (u : Ulam) (t : ℝ≥0) : cellAt α x Y L u t = cellAt α x Y' L' u t := by
    rw [cellAt,cellAt,hB,he]
  have hR (u : Ulam) (s : ℝ≥0) :
      cellRetainedAtAge α x Y L b u s ↔ cellRetainedAtAge α x Y' L' b u s := by
    induction u generalizing s with
    | nil => simp only [cellRetainedAtAge,he]
    | cons j u ih =>
      simpa only [cellRetainedAtAge,he] using and_congr_right (fun _ => ih _)
  have he' : ∀ n, birthTime α x Y' L' (leafAncestor leaf n) ≠ ⊤ := fun n => hB _ ▸ hf n
  obtain ⟨O,_,hO⟩ := exists_taggedPath_observation α
  refine ⟨hB,funext fun u => funext (hA u),fun t => ?_,?_⟩
  · ext u
    simp only [retainedBirths,mem_ofPred_eq,hB,hR]
  · rw [← hO x Y L leaf hY hf, ← hO x Y' L' leaf hY' he',he]

/-- Use a lifetime representative that is positive on every raw seed.
The resulting driver agrees almost surely with the given one. -/
theorem exists_positive_lifetime_driver_version
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (h : IsDriver c ξ ζ μ) :
    ∃ ζ' : E → ℝ≥0∞, IsDriver c ξ ζ' μ ∧ (∀ w, 0 < ζ' w) ∧ ζ =ᵐ[μ] ζ' := by
  let : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let ζ' (w : E) := if ζ w = 0 then ⊤ else ζ w
  have hpos : ∀ᵐ w ∂μ, 0 < ζ w := by
    refine (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const h.measurable_lifetime)).mpr ?_
    change μ {w | (0 : ℝ≥0∞) < ζ w} = 1
    simpa only [ENNReal.coe_zero,NNReal.coe_zero,mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one]
      using h.lifetime_gt 0
  have he : ζ =ᵐ[μ] ζ' := hpos.mono fun w hw => (ite_eq_right hw.ne').symm
  have hm : Measurable ζ' := measurable_const.ite (measurableSet_eq_fun h.measurable_lifetime measurable_const)
    h.measurable_lifetime
  refine ⟨ζ',⟨h.isProbabilityMeasure,h.measurable,hm,h.cadlag,h.zero,h.indep,h.laplace,
    h.indepFun_lifetime.congr he (EventuallyEq.rfl),?_⟩, ?_, he⟩
  · intro t
    rw [← h.lifetime_gt t]
    exact measure_congr (he.mono fun w hw => by simp only [mem_ofPred_eq,hw])
  · intro w
    by_cases hw : ζ w = 0
    · simp [ζ',hw]
    · change 0 < (if ζ w = 0 then ⊤ else ζ w)
      rw [ite_eq_right hw]
      exact pos_of_ne_zero hw

end GrowthFragmentationMartingales.T68W
