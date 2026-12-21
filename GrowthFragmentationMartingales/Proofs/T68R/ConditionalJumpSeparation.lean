/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpEnumeration
public import BGW.ContinuumTrees.ExcursionCarrier
public import BGW.StableTrees.LadderJumpEstimateAux
public import Mathlib.Probability.Independence.InfinitePi

public section

open Set Filter MeasureTheory ProbabilityTheory
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open scoped NNReal ENNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Right-continuous paths are determined by the rational samples. -/
theorem eq_of_eval_rat_eq_of_rightContinuous {f g : ℝ≥0 → ℝ}
    (hf : ∀ t, ContinuousWithinAt f (Ioi t) t) (hg : ∀ t, ContinuousWithinAt g (Ioi t) t)
    (h : ∀ r : ℚ, f (Real.toNNReal r) = g (Real.toNNReal r)) : f = g := by
  funext t
  by_contra hn
  have H : ∀ᶠ s in 𝓝[>] t, f s - g s ∈ ({0} : Set ℝ)ᶜ :=
    ((hf t).sub (hg t)).tendsto
      (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hn))
  obtain ⟨s, hs, hne⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp H
  obtain ⟨r, _, h₁, h₂⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hs
  have hq := h r
  have hz := hne ⟨h₁, h₂⟩
  change f (Real.toNNReal r) - g (Real.toNNReal r) ≠ 0 at hz
  exact hz (sub_eq_zero.mpr hq)

/-- A measurable recovery from rational coordinates agrees with every
càdlàg path pointwise. It can therefore be used in tests where equality
on all inputs, including exceptional inputs, is needed. -/
theorem exists_measurable_cadlag_recovery :
    ∃ R : (ℚ → ℝ) → DLoc, Measurable R ∧
      ∀ f : DLoc, R (fun r : ℚ => f.1 (Real.toNNReal r)) = f := by
  let eval (f : DLoc) (r : ℚ) := f.1 (Real.toNNReal r)
  have he : Measurable eval := Measurable.of_eval fun r => DLoc.measurable_eval _
  have hi : Function.Injective eval := by
    intro f g h
    exact Subtype.ext (eq_of_eval_rat_eq_of_rightContinuous f.2.isRightContinuous g.2.isRightContinuous (congrFun h))
  obtain ⟨R, hR, hInv⟩ := (he.measurableEmbedding hi).exists_measurable_extend
    (measurable_id : Measurable (id : DLoc → DLoc)) (fun _ => ⟨⟨0, IsCadlag.const⟩⟩)
  exact ⟨R, hR, fun f => congrFun hInv f⟩

private theorem measurable_left_value :
    Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim p.1.1 p.2) :=
  BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2

private theorem measurableSet_no_jump_at {W : Type*} [MeasurableSpace W]
    {f : W → DLoc} (hf : Measurable f) {t : W → ℝ≥0} (ht : Measurable t) :
    MeasurableSet {w | Function.leftLim (f w).1 (t w) = (f w).1 (t w)} :=
  measurableSet_eq_fun (measurable_left_value.comp (hf.prodMk ht))
    (DLoc.measurable_eval₂.comp (hf.prodMk ht))

private theorem measurableSet_pair_path_jumps_disjoint :
    MeasurableSet {p : DLoc × DLoc | ∀ t : ℝ≥0,
      Function.leftLim p.1.1 t = p.1.1 t ∨ Function.leftLim p.2.1 t = p.2.1 t} := by
  let T (k : ℕ) (f : DLoc) := (localJumpTimeCover k f).untopD 0
  have hT (k : ℕ) : Measurable (T k) := (localJumpTimeCover_spec.1 k).untopD 0
  let E (k : ℕ) := {p : DLoc × DLoc |
    Function.leftLim p.1.1 (T k p.1) = p.1.1 (T k p.1) ∨
      Function.leftLim p.2.1 (T k p.1) = p.2.1 (T k p.1)}
  have hE (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_no_jump_at measurable_fst ((hT k).comp measurable_fst)).union
      (measurableSet_no_jump_at measurable_snd ((hT k).comp measurable_fst))
  have he : {p : DLoc × DLoc | ∀ t : ℝ≥0,
      Function.leftLim p.1.1 t = p.1.1 t ∨ Function.leftLim p.2.1 t = p.2.1 t} = ⋂ k, E k := by
    ext p
    constructor
    · intro h
      exact mem_iInter.mpr fun k => h (T k p.1)
    · intro h t
      by_cases hl : Function.leftLim p.1.1 t = p.1.1 t
      · exact Or.inl hl
      have ht : 0 < t := by
        by_contra! h
        have h0 : t = 0 := le_antisymm h bot_le
        exact hl (h0 ▸ leftLim_eq_of_isBot isBot_zero)
      obtain ⟨k, hk⟩ := localJumpTimeCover_spec.2 p.1 t ht (Ne.symm hl)
      have hk' : T k p.1 = t := by simp only [T, hk, WithTop.untopD_coe]
      have H : p ∈ E k := mem_iInter.mp h k
      change Function.leftLim p.1.1 (T k p.1) = p.1.1 (T k p.1) ∨
        Function.leftLim p.2.1 (T k p.1) = p.2.1 (T k p.1) at H
      rwa [hk'] at H
  rw [he]
  exact MeasurableSet.iInter hE

/-- Two independent càdlàg paths have disjoint jump times when the
second law has no jump at any deterministic time. -/
theorem ae_prod_disjoint_path_jumps {μ ν : Measure DLoc} [SFinite ν]
    (hν : ∀ t : ℝ≥0, ∀ᵐ f ∂ν, Function.leftLim f.1 t = f.1 t) :
    ∀ᵐ p ∂μ.prod ν, ∀ t : ℝ≥0,
      Function.leftLim p.1.1 t = p.1.1 t ∨ Function.leftLim p.2.1 t = p.2.1 t := by
  apply (Measure.ae_prod_iff_ae_ae measurableSet_pair_path_jumps_disjoint).mpr
  apply ae_of_all
  intro f
  let T (k : ℕ) := (localJumpTimeCover k f).untopD 0
  filter_upwards [ae_all_iff.mpr (fun k => hν (T k))] with g hg t
  by_cases hf : Function.leftLim f.1 t = f.1 t
  · exact Or.inl hf
  have ht : 0 < t := by
    by_contra! h
    have h0 : t = 0 := le_antisymm h bot_le
    exact hf (h0 ▸ leftLim_eq_of_isBot isBot_zero)
  obtain ⟨k, hk⟩ := localJumpTimeCover_spec.2 f t ht (Ne.symm hf)
  exact Or.inr (by simpa only [T, hk, WithTop.untopD_coe] using hg k)

/-- Countably many conditionally independent fresh seeds give
pairwise disjoint jumps in their càdlàg observations, provided
the conditional path law has no fixed-time jumps. The observations
may depend measurably on the shared history and on the individual seed. -/
theorem ae_prod_infinitePi_disjoint_path_jumps
    {A V I : Type*} [MeasurableSpace A] [MeasurableSpace V] [Countable I]
    {μ : Measure A} (σ : I → Measure V) [∀ i, IsProbabilityMeasure (σ i)]
    (F : I → A × V → DLoc) (hF : ∀ i, Measurable (F i))
    (h : ∀ᵐ a ∂μ, ∀ i (t : ℝ≥0), ∀ᵐ w ∂σ i,
      Function.leftLim (F i (a, w)).1 t = (F i (a, w)).1 t) :
    ∀ᵐ p ∂μ.prod (Measure.infinitePi σ), ∀ i j, i ≠ j → ∀ t : ℝ≥0,
      Function.leftLim (F i (p.1, p.2 i)).1 t = (F i (p.1, p.2 i)).1 t ∨
        Function.leftLim (F j (p.1, p.2 j)).1 t = (F j (p.1, p.2 j)).1 t := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ hne => (hne hij).elim
  let Q : A × (I → V) → DLoc × DLoc := fun p => (F i (p.1, p.2 i), F j (p.1, p.2 j))
  have hQ : Measurable Q := ((hF i).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).prodMk
    ((hF j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  refine Filter.Eventually.mono ?_ (fun _ hw _ => hw)
  apply (Measure.ae_prod_iff_ae_ae (hQ measurableSet_pair_path_jumps_disjoint)).mpr
  filter_upwards [h] with a ha
  let G (i : I) (w : V) := F i (a, w)
  have hG (i : I) : Measurable (G i) := (hF i).comp (measurable_const.prodMk measurable_id)
  let κ (i : I) := (σ i).map (G i)
  let (i : I) : IsProbabilityMeasure (κ i) :=
    (Measure.isProbabilityMeasure_map_iff (hG i).aemeasurable).mpr inferInstance
  have hk (t : ℝ≥0) : ∀ᵐ f ∂κ j, Function.leftLim f.1 t = f.1 t :=
    (ae_map_iff (hG j).aemeasurable
      (measurableSet_no_jump_at measurable_id (measurable_const (a := t)))).mpr (ha j t)
  let L : (I → V) → DLoc × DLoc := fun v => (G i (v i), G j (v j))
  have hL : Measurable L := ((hG i).comp (measurable_pi_apply i)).prodMk
    ((hG j).comp (measurable_pi_apply j))
  have hlaw : (Measure.infinitePi σ).map L = (κ i).prod (κ j) := by
    let B : (I → V) → V × V := fun w => (w i, w j)
    have hB : Measurable B := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    change (Measure.infinitePi σ).map (Prod.map (G i) (G j) ∘ B) = _
    rw [← Measure.map_map ((hG i).prodMap (hG j)) hB,
      Measure.infinitePi_map_eval_prod hij, Measure.map_prod_map (σ i) (σ j) (hG i) (hG j)]
  exact ae_of_ae_map hL.aemeasurable (hlaw.symm ▸ ae_prod_disjoint_path_jumps hk)

end GrowthFragmentationMartingales.T68R
