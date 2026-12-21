/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartCandidateDates
public import GrowthFragmentationMartingales.Proofs.T68R.MotherSplitRestart
public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths
public import GrowthFragmentationMartingales.Proofs.P22.KilledCompensation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Xi
open BGW.Skorokhod (DLoc firstJumpAbove_attained)
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N5 N21

private theorem ae_no_live_mark_of_null_sections
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {c : Characteristics} {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (hnull : ∀ l, c.levy {j | (l, j) ∈ B} = 0) :
    ∀ᵐ w ∂μ, ∀ s ∈ jumpTimes (ξ w), (s : ℝ≥0∞) < ζ w →
      (Function.leftLim (ξ w) s, signedJump (ξ w) s) ∉ B := by
  let H : (ℝ≥0 × ℝ × ℝ) → ℝ≥0∞ := (Prod.snd ⁻¹' B).indicator (fun _ => 1)
  have hH : Measurable H := measurable_const.indicator (measurable_snd hB)
  let G (w : W) : ℝ≥0∞ := ∑' s : jumpTimes (ξ w),
    if (s.1 : ℝ≥0∞) < ζ w
    then H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1) else 0
  have hG : Measurable G :=
    (measurable_killed_jumpSum hH).comp (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
  have hz : (∫⁻ w, G w ∂μ) = 0 := by
    rw [show (∫⁻ w, G w ∂μ) = _ from compensation_killed hξ hH]
    have hzero (s : ℝ≥0) (w : W) :
        (∫⁻ j, if (s : ℝ≥0∞) < ζ w then H (s, ξ w s, j) else 0 ∂c.levy) = 0 := by
      by_cases hs : (s : ℝ≥0∞) < ζ w
      · simp only [hs, ite_true]
        let C := (fun j => (ξ w s, j)) ⁻¹' B
        have hC : MeasurableSet C := (measurable_const.prodMk measurable_id) hB
        change (∫⁻ j, C.indicator (fun _ => (1 : ℝ≥0∞)) j ∂c.levy) = 0
        rw [lintegral_indicator hC, setLIntegral_one]
        exact hnull _
      · simp only [hs, ite_false, lintegral_zero]
    simp_rw [hzero, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff hG).mp hz] with w hw s hs hlive hb
  have H' := ENNReal.le_tsum (f := fun s : jumpTimes (ξ w) =>
    if (s.1 : ℝ≥0∞) < ζ w then H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1)
    else 0) ⟨s, hs⟩
  have hmem : (s, Function.leftLim (ξ w) s, signedJump (ξ w) s) ∈ Prod.snd ⁻¹' B := hb
  change (if (s : ℝ≥0∞) < ζ w then H (s, Function.leftLim (ξ w) s, signedJump (ξ w) s)
      else 0) ≤ G w at H'
  simp only [hlive, ite_true, H, indicator_of_mem hmem, hw] at H'
  exact one_pos.not_ge H'

/-- The selected history records the left value and signed mark of
the original live jump. -/
@[expose] noncomputable def stoppedHistoryMark (h : ℝ≥0 × DLoc) : ℝ × ℝ :=
  (Function.leftLim h.2.1 h.1, signedJump h.2.1 h.1)

theorem measurable_stoppedHistoryMark : Measurable stoppedHistoryMark := by
  have hm : Measurable (fun h : ℝ≥0 × DLoc => Function.leftLim h.2.1 h.1) :=
    (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2).comp measurable_swap
  exact hm.prodMk ((DLoc.measurable_eval₂.comp measurable_swap).sub hm)

private theorem stoppedHistoryMark_jumpCutHistory (i : JumpCutIndex) (f : DLoc)
    (hi : jumpCut i f.1 < ⊤) :
    stoppedHistoryMark (jumpCutHistory i f) =
      let s := (jumpCut i f.1).toNNReal
      (Function.leftLim f.1 s, signedJump f.1 s) := by
  let s := (jumpCut i f.1).toNNReal
  let g := driverPrefix s f
  have hε : 0 < (i.2.val : ℝ) := by exact_mod_cast i.2.property
  have hA := firstJumpAbove_attained f.2 (i.1 : ℝ≥0) hε (ENNReal.coe_toNNReal hi.ne).symm
  have hs : 0 < s := zero_le.trans_lt hA.1
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hlim : Function.leftLim g.1 s = Function.leftLim f.1 s := by
    apply leftLim_eq_of_tendsto
    refine (f.2.tendsto_nhdsLT_leftLim s).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change f.1 t = f.1 (min t s)
    rw [min_eq_left (mem_Iio.mp ht).le]
  change (Function.leftLim g.1 s, g.1 s - Function.leftLim g.1 s) = _
  have hg : g.1 s = f.1 s := by change f.1 (min s s) = _; rw [min_self]
  rw [hlim, hg]
  rfl

/-- A measurable mark test with null Lévy sections is avoided after
restricting to any measurable live stopped history and adjoining an
independent seed. The test can depend on that seed. -/
theorem ae_stoppedHistory_prod_no_mark
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [SFinite σ] {c : Characteristics}
    {ξ : W → Path} {ζ : W → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    (i : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut i (ξ w) < ζ w)
    {B : Set ((ℝ × ℝ) × V)} (hB : MeasurableSet B)
    (hnull : ∀ v l, c.levy {j | ((l, j), v) ∈ B} = 0) :
    let H (w : W) := jumpCutHistory i (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod σ, (stoppedHistoryMark p.1, p.2) ∉ B := by
  intro H
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  have hH : Measurable H := (measurable_jumpCutHistory i).comp (N4.measurable_driverPath hξ)
  have hmeas : MeasurableSet {p : (ℝ≥0 × DLoc) × V | (stoppedHistoryMark p.1, p.2) ∈ B} :=
    (measurable_stoppedHistoryMark.prodMap measurable_id) hB
  apply (Measure.ae_prod_iff_ae_ae hmeas.compl).mpr
  apply (Measure.ae_ae_comm hmeas.compl).mpr
  apply ae_of_all
  intro v
  let C := (fun p : ℝ × ℝ => (p, v)) ⁻¹' B
  have hC : MeasurableSet C := (measurable_id.prodMk measurable_const) hB
  have hc := ae_no_live_mark_of_null_sections hξ hC (hnull v)
  apply (ae_map_iff hH.aemeasurable
    (((measurable_stoppedHistoryMark.prodMk measurable_const) hB).compl)).mpr
  filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hE] with w hw he
  have hlive' := hlive w he
  have hfin := hlive'.trans_le le_top
  let s := (jumpCut i (ξ w)).toNNReal
  have hε : 0 < (i.2.val : ℝ) := by exact_mod_cast i.2.property
  have hA := firstJumpAbove_attained (hξ.cadlag w) (i.1 : ℝ≥0) hε
    (ENNReal.coe_toNNReal hfin.ne).symm
  have hs : s ∈ jumpTimes (ξ w) := by
    refine ⟨zero_le.trans_lt hA.1, ?_⟩
    intro hz
    have H' := hA.2.1
    change (i.2.val : ℝ) < |signedJump (ξ w) s| at H'
    rw [hz, abs_zero] at H'
    exact hε.not_gt H'
  have heq := stoppedHistoryMark_jumpCutHistory i (N4.driverPath hξ w) hfin
  change stoppedHistoryMark (H w) = (Function.leftLim (ξ w) s, signedJump (ξ w) s) at heq
  change (stoppedHistoryMark (H w), v) ∉ B
  rw [heq]
  exact hw s hs (by simpa only [s, ENNReal.coe_toNNReal hfin.ne] using hlive')

/-- The selected split history, with independent seeds appended, has
no positive finite collision between any pair of monotone candidate
ages at the two complementary restart masses. -/
theorem ae_stoppedHistory_prod_restartCandidate_disjoint
    {W V I J : Type*} [MeasurableSpace W] [MeasurableSpace V] [Countable I] [Countable J]
    {μ : Measure W} {σ : Measure V} [SFinite σ] {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) (b : ℝ≥0)
    {C : I → V × ℝ → ℝ≥0∞} {D : J → V × ℝ → ℝ≥0∞}
    (hC : ∀ i, Measurable (C i)) (hD : ∀ j, Measurable (D j))
    (hCa : ∀ i v, Antitone (fun z => C i (v, z)))
    (hDa : ∀ j v, Antitone (fun z => D j (v, z))) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod σ,
      let a := stoppedHistoryMark p.1
      let P := (x * Real.exp a.1).toNNReal
      let m := ((P : ℝ) * Real.exp a.2).toNNReal
      a.2 < 0 → ∀ i j, ∀ t : ℝ≥0∞, 0 < t → t < ⊤ →
        restartCandidateDate β b (fun z => C i (p.2, z)) m = t →
        restartCandidateDate β b (fun z => D j (p.2, z)) (P - m) ≠ t := by
  intro H
  let P (a : (ℝ × ℝ) × V) := (x * Real.exp a.1.1).toNNReal
  let m (a : (ℝ × ℝ) × V) := ((P a : ℝ) * Real.exp a.1.2).toNNReal
  let L (i : I) (a : (ℝ × ℝ) × V) := restartCandidateDate β b (fun z => C i (a.2, z)) (m a)
  let R (j : J) (a : (ℝ × ℝ) × V) := restartCandidateDate β b (fun z => D j (a.2, z)) (P a - m a)
  have hP : Measurable P := continuous_real_toNNReal.measurable.comp
    (measurable_const.mul (Real.measurable_exp.comp measurable_fst.fst))
  have hm : Measurable m := continuous_real_toNNReal.measurable.comp
    ((measurable_coe_nnreal_real.comp hP).mul (Real.measurable_exp.comp measurable_fst.snd))
  have hF {K : V × ℝ → ℝ≥0∞} (hK : Measurable K)
      {f : (ℝ × ℝ) × V → ℝ≥0} (hf : Measurable f) :
      Measurable (fun a => restartCandidateDate β b (fun z => K (a.2, z)) (f a)) := by
    exact (measurable_coe_nnreal_ennreal.comp
      ((NNReal.continuous_rpow_const hβ.le).measurable.comp hf)).mul
      (hK.comp (measurable_snd.prodMk (measurable_const.div (measurable_coe_nnreal_real.comp hf))))
  have hL (i : I) : Measurable (L i) := hF (hC i) hm
  have hR (j : J) : Measurable (R j) := hF (hD j) (hP.sub hm)
  let B (i : I) (j : J) := {a : (ℝ × ℝ) × V | a.1.2 < 0 ∧ 0 < L i a ∧ L i a < ⊤ ∧ L i a = R j a}
  have hB (i : I) (j : J) : MeasurableSet (B i j) :=
    (measurableSet_lt measurable_fst.snd measurable_const).inter
      ((measurableSet_lt measurable_const (hL i)).inter
        ((measurableSet_lt (hL i) measurable_const).inter (measurableSet_eq_fun (hL i) (hR j))))
  have hn (i : I) (j : J) : ∀ v l, c.levy {z | ((l, z), v) ∈ B i j} = 0 := by
    intro v l
    exact measure_restartCandidateDate_collision c.levy hβ b ((x * Real.exp l).toNNReal)
      (Real.toNNReal_pos.mpr (mul_pos hx (Real.exp_pos _))) (hCa i v) (hDa j v)
  have he := ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
    ae_stoppedHistory_prod_no_mark (σ := σ) hξ k hE hlive (hB i j) (hn i j))
  filter_upwards [he] with p hp
  dsimp only
  intro hneg i j t ht ht' hi hj
  change L i (stoppedHistoryMark p.1, p.2) = t at hi
  change R j (stoppedHistoryMark p.1, p.2) = t at hj
  exact hp i j ⟨hneg, hi.symm ▸ ht, hi.symm ▸ ht', hi.trans hj.symm⟩

/-- The two inherited cutoffs avoid any countable list of measurable
exceptional levels of the independent restart seeds. -/
theorem ae_stoppedHistory_prod_inherited_cutoff_avoid
    {W V I : Type*} [MeasurableSpace W] [MeasurableSpace V] [Countable I]
    {μ : Measure W} {σ : Measure V} [SFinite σ] {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    {K : I → V → ℝ} (hK : ∀ i, Measurable (K i)) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod σ,
      let a := stoppedHistoryMark p.1
      let P := x * Real.exp a.1
      let m := P * Real.exp a.2
      a.2 < 0 → ∀ i, b / m ≠ K i p.2 ∧ b / (P - m) ≠ K i p.2 := by
  intro H
  let P (a : (ℝ × ℝ) × V) := x * Real.exp a.1.1
  let m (a : (ℝ × ℝ) × V) := P a * Real.exp a.1.2
  have hP : Measurable P := measurable_const.mul (Real.measurable_exp.comp measurable_fst.fst)
  have hm : Measurable m := hP.mul (Real.measurable_exp.comp measurable_fst.snd)
  let B (i : I) := {a : (ℝ × ℝ) × V | a.1.2 < 0 ∧
    (b / m a = K i a.2 ∨ b / (P a - m a) = K i a.2)}
  have hB (i : I) : MeasurableSet (B i) :=
    (measurableSet_lt measurable_fst.snd measurable_const).inter
      ((measurableSet_eq_fun (measurable_const.div hm) ((hK i).comp measurable_snd)).union
        (measurableSet_eq_fun (measurable_const.div (hP.sub hm)) ((hK i).comp measurable_snd)))
  have hn (i : I) (v : V) (l : ℝ) : c.levy {j | ((l, j), v) ∈ B i} = 0 := by
    let P₀ := x * Real.exp l
    have hP₀ : 0 < P₀ := mul_pos hx (Real.exp_pos _)
    have hM : StrictMono (fun z : ℝ => P₀ * Real.exp z) :=
      fun z z' hz => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hz) hP₀
    have he : {j | ((l, j), v) ∈ B i} = ({z : ℝ | z < 0 ∧ b / (P₀ * Real.exp z) = K i v} ∪
      {z : ℝ | z < 0 ∧ b / (P₀ - P₀ * Real.exp z) = K i v}) := by
      ext z
      exact and_or_left
    rw [he, measure_union_null_iff]
    constructor <;> apply Set.Subsingleton.measure_zero
    · intro z hz z' hz'
      apply hM.injective
      apply inv_injective
      apply mul_left_cancel₀ hb.ne'
      simpa only [div_eq_mul_inv] using hz.2.trans hz'.2.symm
    · intro z hz z' hz'
      apply hM.injective
      have hh := inv_injective (mul_left_cancel₀ hb.ne'
        (by simpa only [div_eq_mul_inv] using hz.2.trans hz'.2.symm :
          b * (P₀ - P₀ * Real.exp z)⁻¹ = b * (P₀ - P₀ * Real.exp z')⁻¹))
      linarith
  have he := ae_all_iff.mpr fun i => ae_stoppedHistory_prod_no_mark (σ := σ) hξ k hE hlive (hB i) (hn i)
  filter_upwards [he] with p hp
  dsimp only
  intro hneg i
  exact ⟨fun h => hp i ⟨hneg, Or.inl h⟩, fun h => hp i ⟨hneg, Or.inr h⟩⟩

/-- The two fractions inherited at a split avoid any prescribed countable
set of cutoffs on the stopped-history space itself. -/
theorem ae_stoppedHistory_inherited_cutoff_avoid
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {x b : ℝ} (hx : 0 < x) (hb : 0 < b) {B : Set ℝ} (hB : B.Countable) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ h ∂(μ.restrict E).map H,
      let a := stoppedHistoryMark h
      let P := x * Real.exp a.1
      let m := P * Real.exp a.2
      a.2 < 0 → b / m ∉ B ∧ b / (P - m) ∉ B := by
  intro H
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : Countable B := hB.to_subtype
  have ha := ae_stoppedHistory_prod_inherited_cutoff_avoid
    (σ := Measure.dirac ()) hξ k hE hlive hx hb (K := fun (i : B) _ => i.val)
    (fun _ => measurable_const)
  dsimp only at ha
  rw [Measure.prod_dirac] at ha
  have hp := ae_of_ae_map (measurable_id.prodMk (measurable_const (a := ()))).aemeasurable ha
  filter_upwards [hp] with h hh
  dsimp only at hh ⊢
  intro hneg
  exact ⟨fun hm => (hh hneg ⟨_, hm⟩).1 rfl, fun hm => (hh hneg ⟨_, hm⟩).2 rfl⟩

/-- The restarted readouts in the stopped-history product law have
disjoint discontinuity times after their common activation. All
binary addresses are covered at once, including cutoff erasures. -/
theorem ae_stoppedHistory_prod_restart_readouts_disjoint
    {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    {μ : Measure W} {σ : Measure V} [SFinite σ] {c : Characteristics}
    [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (k : JumpCutIndex) {E : Set W} (hE : MeasurableSet E)
    (hlive : ∀ w ∈ E, jumpCut k (ξ w) < ζ w)
    {x α : ℝ} (hx : 0 < x) (hα : α < 0) {b : ℝ≥0} (hb : 0 < b)
    {y₁ y₂ : V → Ulam → Path} {z₁ z₂ : V → Ulam → ℝ≥0∞}
    (h₁ : IsCellDriving c y₁ z₁ σ) (h₂ : IsCellDriving c y₂ z₂ σ)
    (hcad₁ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cellAt α 1 (y₁ v) (z₁ v) u))
    (hcad₂ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cellAt α 1 (y₂ v) (z₂ v) u))
    (hage₁ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cell α 1 (y₁ v) (z₁ v) u))
    (hage₂ : ∀ᵐ v ∂σ, ∀ u, IsCadlag (cell α 1 (y₂ v) (z₂ v) u))
    (hfin₁ : ∀ᵐ v ∂σ, ∀ d > (0 : ℝ), ∀ T, (retainedBirths α 1 d (y₁ v) (z₁ v) T).Finite)
    (hfin₂ : ∀ᵐ v ∂σ, ∀ d > (0 : ℝ), ∀ T, (retainedBirths α 1 d (y₂ v) (z₂ v) T).Finite) :
    let H (w : W) := jumpCutHistory k (N4.driverPath hξ w)
    ∀ᵐ p ∂((μ.restrict E).map H).prod σ,
      let a := stoppedHistoryMark p.1
      let P := (x * Real.exp a.1).toNNReal
      let m := ((P : ℝ) * Real.exp a.2).toNNReal
      a.2 < 0 → ∀ t : ℝ≥0, 0 < t → ∀ v w : List Bool,
        ContinuousAt (fun s => cellBinaryReadout α (m : ℝ) b (y₁ p.2) (z₁ p.2) s v) t ∨
        ContinuousAt (fun s => cellBinaryReadout α ((P - m : ℝ≥0) : ℝ) b (y₂ p.2) (z₂ p.2) s w) t := by
  intro H
  let ν := (μ.restrict E).map H
  obtain ⟨C, hC, hCa, _, hCcover⟩ := exists_measurable_unit_restartDateFamily h₁ α hcad₁
  obtain ⟨D, hD, hDa, _, hDcover⟩ := exists_measurable_unit_restartDateFamily h₂ α hcad₂
  choose F₁ hF₁ hEq₁ using fun u : Ulam => Xi.exists_measurable_cadlag_version
    (fun s => (measurable_cell_age_eval h₁ α 1 u).comp (measurable_id.prodMk measurable_const))
    (hage₁.mono fun v hv => hv u)
  choose F₂ hF₂ hEq₂ using fun u : Ulam => Xi.exists_measurable_cadlag_version
    (fun s => (measurable_cell_age_eval h₂ α 1 u).comp (measurable_id.prodMk measurable_const))
    (hage₂.mono fun v hv => hv u)
  let K (i : Ulam × ℚ × Bool) (v : V) :=
    sInf ((if i.2.2 then (F₂ i.1 v).1 else (F₁ i.1 v).1) '' Iic (i.2.1 : ℝ).toNNReal)
  have hK (i : Ulam × ℚ × Bool) : Measurable (K i) := by
    obtain ⟨u, r, bit⟩ := i
    cases bit
    · exact (measurable_dloc_prefixInf _).comp (hF₁ u)
    · exact (measurable_dloc_prefixInf _).comp (hF₂ u)
  have havoid := ae_stoppedHistory_prod_inherited_cutoff_avoid
    (σ := σ) hξ k hE hlive hx (show 0 < (b : ℝ) from hb) hK
  have hsep := ae_stoppedHistory_prod_restartCandidate_disjoint
    (σ := σ) hξ k hE hlive hx (neg_pos.mpr hα) b hC hD hCa hDa
  have hgood : ∀ᵐ v ∂σ, (∀ u, IsCadlag (cell α 1 (y₁ v) (z₁ v) u)) ∧
      (∀ u, IsCadlag (cell α 1 (y₂ v) (z₂ v) u)) ∧
      (∀ u, (F₁ u v).1 = cell α 1 (y₁ v) (z₁ v) u) ∧
      (∀ u, (F₂ u v).1 = cell α 1 (y₂ v) (z₂ v) u) := by
    filter_upwards [hage₁, hage₂, ae_all_iff.mpr hEq₁, ae_all_iff.mpr hEq₂] with v hv₁ hv₂ e₁ e₂
    exact ⟨hv₁, hv₂, e₁, e₂⟩
  filter_upwards [havoid, hsep, (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hgood,
    (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hCcover, (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hDcover,
    (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hfin₁, (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hfin₂] with p ha hsep Hgood hcov₁ hcov₂ hf₁ hf₂
  dsimp only
  intro hneg t ht v w
  let a := stoppedHistoryMark p.1
  let P := (x * Real.exp a.1).toNNReal
  let m := ((P : ℝ) * Real.exp a.2).toNNReal
  have hPr : (P : ℝ) = x * Real.exp a.1 :=
    Real.coe_toNNReal _ (mul_pos hx (Real.exp_pos _)).le
  have hP : 0 < P := Real.toNNReal_pos.mpr (mul_pos hx (Real.exp_pos _))
  have hmrpos : 0 < (P : ℝ) * Real.exp a.2 := mul_pos (show 0 < (P : ℝ) from hP) (Real.exp_pos _)
  have hm : 0 < m := Real.toNNReal_pos.mpr hmrpos
  have hmr : (m : ℝ) = (P : ℝ) * Real.exp a.2 := Real.coe_toNNReal _ hmrpos.le
  have hmP : m < P := NNReal.coe_lt_coe.mp (hmr ▸
    mul_lt_of_lt_one_right (show 0 < (P : ℝ) from hP) (Real.exp_lt_one_iff.mpr hneg))
  have h₀ : 0 < P - m := tsub_pos_of_lt hmP
  have hleft (u : Ulam) : (b : ℝ) / m ∉ rationalPrefixInfima (cell α 1 (y₁ p.2) (z₁ p.2) u) := by
    rintro ⟨r, hr⟩
    have H := (ha hneg (u, r, false)).1
    change (b : ℝ) / (x * Real.exp a.1 * Real.exp a.2) ≠ _ at H
    rw [← hPr, ← hmr] at H
    exact H (by simpa only [K, Bool.false_eq_true, ite_false, Hgood.2.2.1 u] using hr.symm)
  have hright (u : Ulam) : (b : ℝ) / ((P - m : ℝ≥0) : ℝ) ∉
      rationalPrefixInfima (cell α 1 (y₂ p.2) (z₂ p.2) u) := by
    rintro ⟨r, hr⟩
    have H := (ha hneg (u, r, true)).2
    change (b : ℝ) / (x * Real.exp a.1 - x * Real.exp a.1 * Real.exp a.2) ≠ _ at H
    rw [← hPr, ← hmr, ← NNReal.coe_sub hmP.le] at H
    exact H (by simpa only [K, ite_true, Hgood.2.2.2 u] using hr.symm)
  by_contra! h
  have hfL := hf₁ _ (div_pos hb hm)
  have hfR := hf₂ _ (div_pos hb h₀)
  obtain ⟨i, hi⟩ := exists_restartCandidateDate_of_discontinuous b m hm (y₁ p.2) (z₁ p.2)
    (fun i d => C i (p.2, d)) (hcov₁ _ (fun u => ⟨Hgood.1 u, hleft u⟩) hfL) hfL ht v h.1
  obtain ⟨j, hj⟩ := exists_restartCandidateDate_of_discontinuous b (P - m) h₀ (y₂ p.2) (z₂ p.2)
    (fun i d => D i (p.2, d)) (hcov₂ _ (fun u => ⟨Hgood.2.1 u, hright u⟩) hfR) hfR ht w h.2
  exact hsep hneg i j (t : ℝ≥0∞) (ENNReal.coe_pos.mpr ht) ENNReal.coe_lt_top hi hj

/-- The ordinary unit tree satisfies the path and finiteness conditions
for the restart date cover at every positive inherited cutoff. -/
theorem ae_ordinary_restart_candidate_conditions
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) :
    ∀ᵐ w ∂μ, (∀ u, IsCadlag (cellAt (1 - θ) 1 (ξ w) (ζ w) u)) ∧
      (∀ u, IsCadlag (cell (1 - θ) 1 (ξ w) (ζ w) u)) ∧
      ∀ b > (0 : ℝ), ∀ T, (retainedBirths (1 - θ) 1 b (ξ w) (ζ w) T).Finite := by
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hq.2.2.2.2.1.le⟩
  have ha : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hhalf hL hc').symm ▸ had
  have hfin (r : ℚ) : ∀ᵐ w ∂μ, (0 : ℝ) < r →
      {u : Ulam | ∃ t, (r : ℝ) ≤ cellAt (1 - θ) 1 (ξ w) (ζ w) u t}.Finite := by
    by_cases hr : (0 : ℝ) < r
    · filter_upwards [ae_finite_labels_ever_above hξ ha zero_le_one hr] with w hw
      exact fun _ => hw
    · exact ae_of_all _ fun _ h => (hr h).elim
  filter_upwards [ae_unit_cellProcess_isCadlag_of_proposition6_6 h66 hq hθ hL hξ,
    ae_all_iff.mpr hfin] with w hunit hf
  have hdriver (u : Ulam) := (hξ.isDriver u).cadlag w
  refine ⟨isCadlag_cellAt_of_unit zero_le_one hdriver hunit, ?_, ?_⟩
  · intro u
    cases u with
    | nil => exact hunit []
    | cons j u =>
      apply isCadlag_cellProcess_of_unit (hdriver _) (hunit _)
      unfold negJumpSize negJump
      split_ifs with h h'
      · exact sub_nonneg.mpr h'.2.le
      · exact le_rfl
      · exact le_rfl
  · intro b hb T
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hb
    exact finite_retainedBirths ((hf r hr).subset fun u ⟨t, _, ht⟩ => ⟨t, hr'.le.trans ht.le⟩)

end GrowthFragmentationMartingales.T68R
