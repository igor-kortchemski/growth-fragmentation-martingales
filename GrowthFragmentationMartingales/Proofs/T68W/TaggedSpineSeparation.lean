/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryReadout
public import GrowthFragmentationMartingales.Proofs.T68R.BirthThresholds
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRegularity
public import GrowthFragmentationMartingales.Proofs.T68.PopulationFinite

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.Xi (signedJump)
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open scoped NNReal ENNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 N5 N6 N21 N28

private theorem ae_driver_strictDaughter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    (hc : c.levy (Iic (-Real.log 2)) = 0) :
    ∀ᵐ w ∂μ, ∀ (α x : ℝ) (t : ℝ≥0), 0 < negJump (cellProcess α x (ξ w) (ζ w)) t →
      negJump (cellProcess α x (ξ w) (ζ w)) t < cellProcess α x (ξ w) (ζ w) t := by
  have H := T68R.ae_driver_jump_avoids_null_sections hξ
    (A := Prod.snd ⁻¹' Iic (-Real.log 2)) (measurable_snd measurableSet_Iic) (fun _ => hc)
  filter_upwards [H] with w hw α x t ht
  have hx : 0 < x := by by_contra hn; simp [cellProcess,hn,negJump] at ht
  have ht0 : 0 < t := by
    by_contra! h
    rw [le_antisymm h zero_le,negJump_zero] at ht
    exact (lt_irrefl _) ht
  obtain ⟨s,hs0,hs,hj,he⟩ := N5.exists_eventTime_of_negJump_pos (hξ.cadlag w) hx ht0 ht
  have hsigned : -Real.log 2 < signedJump (ξ w) s :=
    lt_of_not_ge (hw s ⟨hs0,hj.ne⟩)
  have he' : (1 / 2 : ℝ) < Real.exp (signedJump (ξ w) s) := by
    have H := Real.exp_lt_exp.mpr hsigned
    rwa [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2),inv_eq_one_div] at H
  rw [← he,N5.negJump_eventTime (hξ.cadlag w) hx hs0 hs,ite_eq_left hj,
    N5.cellProcess_eventTime (hξ.cadlag w) hx hs]
  have H : ξ w s = Function.leftLim (ξ w) s + signedJump (ξ w) s := by unfold signedJump; ring
  conv_rhs => rw [H,Real.exp_add,← mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hx (Real.exp_pos _))

private theorem measurableSet_badDaughterPath :
    MeasurableSet {g : DLoc | ∃ t, 0 < negJump g.1 t ∧ g.1 t ≤ negJump g.1 t} := by
  let j (k : ℕ) (g : DLoc) := (localJumpTimeCover k g).untopD 0
  have hj (k : ℕ) : Measurable (j k) := (localJumpTimeCover_spec.1 k).untopD 0
  have he : {g : DLoc | ∃ t, 0 < negJump g.1 t ∧ g.1 t ≤ negJump g.1 t} =
      ⋃ k : ℕ, {g : DLoc | 0 < negJump g.1 (j k g) ∧ g.1 (j k g) ≤ negJump g.1 (j k g)} := by
    ext g
    simp only [mem_ofPred_eq,mem_iUnion]
    refine ⟨?_,fun ⟨k,hk⟩ => ⟨_,hk⟩⟩
    rintro ⟨t,ht,hbad⟩
    have ht0 : 0 < t := by
      by_contra! hn
      rw [le_antisymm hn zero_le,negJump_zero] at ht
      exact (lt_irrefl _) ht
    have hne : g.1 t ≠ Function.leftLim g.1 t := by
      intro he
      simp [negJump,he] at ht
    obtain ⟨k,hk⟩ := localJumpTimeCover_spec.2 g t ht0 hne
    have hh : j k g = t := by dsimp [j]; rw [hk]; rfl
    exact ⟨k,by rw [hh]; exact ⟨ht,hbad⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun k => ?_
  have hPair := measurable_id.prodMk (hj k)
  have hv := DLoc.measurable_eval₂.comp hPair
  have hprev := (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂
    fun g => g.2).comp hPair
  have hm : Measurable (fun g : DLoc => negJump g.1 (j k g)) :=
    (hprev.sub hv).ite ((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv hprev))
      measurable_const
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hv hm)

private theorem measurableSet_badDaughterHistory {A : Type*} [MeasurableSpace A]
    {α : ℝ} {X : A → Path} (hX : ∀ t, Measurable (fun a => X a t))
    (hrealize : ∀ a, ∃ z y l, IsCadlag y ∧ X a = cellProcess α z y l) :
    MeasurableSet {a | ∃ t, 0 < negJump (X a) t ∧ X a t ≤ negJump (X a) t} := by
  have hc (s : ℝ≥0) (a : A) (ha : 0 < X a s) : IsCadlag (fun t => X a (min t s)) := by
    obtain ⟨z,y,l,hy,he⟩ := hrealize a
    have hz : 0 < z := by by_contra hn; simp [he,cellProcess,hn] at ha
    simpa only [he] using isCadlag_cellProcess_stop hy hz (he ▸ ha)
  let C (s : ℝ≥0) (a : A) : DLoc :=
    if ha : 0 < X a s then ⟨_,hc s a ha⟩ else ⟨0,IsCadlag.const⟩
  have hv (s : ℝ≥0) (a : A) (t : ℝ≥0) : (C s a).1 t =
      if 0 < X a s then X a (min t s) else 0 := by by_cases h : 0 < X a s <;> simp [C,h]
  have hM (s : ℝ≥0) : Measurable (C s) := measurable_dloc_of_eval fun t => by
    simp only [hv]
    exact (hX (min t s)).ite (measurableSet_lt measurable_const (hX s)) measurable_const
  let B := {g : DLoc | ∃ t, 0 < negJump g.1 t ∧ g.1 t ≤ negJump g.1 t}
  have he : {a | ∃ t, 0 < negJump (X a) t ∧ X a t ≤ negJump (X a) t} =
      ⋃ r : ℚ, C (r : ℝ).toNNReal ⁻¹' B := by
    ext a
    simp only [mem_ofPred_eq,mem_iUnion,mem_preimage,B]
    constructor
    · rintro ⟨t,ht,hbad⟩
      have hpos : 0 < X a t := by
        unfold negJump at ht
        split at ht
        · rename_i h
          exact h.1
        · exact (lt_irrefl _ ht).elim
      obtain ⟨z,y,l,hy,he⟩ := hrealize a
      have hz : 0 < z := by by_contra hn; simp [he,cellProcess,hn] at hpos
      let d := clockScale α z
      have hdiv {s : ℝ≥0} : (s : ℝ≥0∞) < lampertiTotal α y l / d ↔
          (↑(d*s) : ℝ≥0∞) < lampertiTotal α y l := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.mpr (clockScale_pos hz).ne'))
          (Or.inl ENNReal.coe_ne_top),ENNReal.coe_mul,mul_comm]
      obtain ⟨r,_,hrt,hr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp
        (hdiv.mpr ((cellProcess_pos_iff hy hz t).mp (he ▸ hpos)))
      let s := (r : ℝ).toNNReal
      have hts : t ≤ s := (ENNReal.coe_lt_coe.mp hrt).le
      have hs : 0 < X a s := he.symm ▸ (cellProcess_pos_iff hy hz s).mpr (hdiv.mp hr)
      refine ⟨r,t,?_⟩
      change 0 < negJump (C s a).1 t ∧ (C s a).1 t ≤ negJump (C s a).1 t
      have hC : (C s a).1 = fun v => X a (min v s) := funext fun v => by rw [hv,ite_eq_left hs]
      simpa only [hC,negJump_stop (hc s a hs),ite_eq_left hts,min_eq_left hts] using And.intro ht hbad
    · rintro ⟨r,t,ht,hbad⟩
      let s := (r : ℝ).toNNReal
      have hs : 0 < X a s := by
        by_contra hn
        have hC : (C s a).1 = 0 := by simp [C,hn]
        simp [show (C (r : ℝ).toNNReal a).1 = 0 from hC,negJump] at ht
      have hC : (C s a).1 = fun v => X a (min v s) := funext fun v => by rw [hv,ite_eq_left hs]
      change 0 < negJump (C s a).1 t at ht
      change (C s a).1 t ≤ negJump (C s a).1 t at hbad
      rw [hC,negJump_stop (hc s a hs)] at ht hbad
      by_cases hts : t ≤ s
      · rw [ite_eq_left hts] at ht
        simp only [ite_eq_left hts,min_eq_left hts] at hbad
        exact ⟨t,ht,hbad⟩
      · rw [ite_eq_right hts] at ht
        exact (lt_irrefl _ ht).elim
  rw [he]
  exact MeasurableSet.iUnion fun r => hM _ measurableSet_badDaughterPath

private theorem ae_strictDaughter_environment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (hc : c.levy (Iic (-Real.log 2)) = 0) (α x : ℝ) :
    ∀ᵐ w ∂μ, ∀ u t, 0 < negJump (cell α x (ξ w) (ζ w) u) t →
      negJump (cell α x (ξ w) (ζ w) u) t < cell α x (ξ w) (ζ w) u t := by
  apply ae_all_iff.mpr
  intro u
  filter_upwards [ae_driver_strictDaughter (h.isDriver u) hc] with w hw t ht
  rw [cell_eq_cellProcess] at ht ⊢
  exact hw α _ t ht

/-- Under a generational tilt every positive daughter is strictly smaller
than its continuing mother, as in the original environment. -/
theorem ae_tilted_strictDaughter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x ω : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hc : c.levy (Iic (-Real.log 2)) = 0) :
    ∀ᵐ w ∂P, ∀ u t, 0 < negJump (cell α x (ξ w.1) (ζ w.1) u) t →
      negJump (cell α x (ξ w.1) (ζ w.1) u) t < cell α x (ξ w.1) (ζ w.1) u t := by
  apply ae_all_iff.mpr
  intro u
  let X w := cell α x (ξ w) (ζ w) u
  let S := {w | ∃ t, 0 < negJump (X w) t ∧ X w t ≤ negJump (X w) t}
  have hnull : μ S = 0 := measure_eq_zero_iff_ae_notMem.mpr (by
    filter_upwards [ae_strictDaughter_environment h hc α x] with w hw
    rintro ⟨t,ht,ht'⟩
    exact (hw u t ht).not_ge ht')
  have hm : MeasurableSet[genFiltration α x ξ ζ u.length] S :=
    @measurableSet_badDaughterHistory Ω (genFiltration α x ξ ζ u.length) α X
      (fun t => measurable_cell_eval_generation le_rfl t)
      (fun w => ⟨initialSize α x (ξ w) (ζ w) u,ξ w u,ζ w u,(h.isDriver u).cadlag w,
        cell_eq_cellProcess _ _ _ _ _⟩)
  filter_upwards [ae_tilted_of_ae_generation h hP hm hnull] with w hw t ht
  exact lt_of_not_ge fun hn => hw ⟨t,ht,hn⟩

/-- Under the area tilt every positive daughter is strictly smaller
than its continuing mother. -/
theorem ae_areaTilted_strictDaughter {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α ω : ℝ} {Ar : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}
    (h : IsCellDriving c ξ ζ μ) (hP : IsAreaTiltedLaw 1 μ ω Ar P)
    (hc : c.levy (Iic (-Real.log 2)) = 0) :
    ∀ᵐ w ∂P, ∀ u t, 0 < negJump (cell α 1 (ξ w.1) (ζ w.1) u) t →
      negJump (cell α 1 (ξ w.1) (ζ w.1) u) t < cell α 1 (ξ w.1) (ζ w.1) u t :=
  ae_areaTilted_of_ae hP (ae_strictDaughter_environment h hc α 1)

end GrowthFragmentationMartingales.T68W
