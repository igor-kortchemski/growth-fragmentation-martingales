/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BinaryPath
public import GrowthFragmentationMartingales.Proofs.T68R.GoodCutoffs
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open N6

private theorem cell_age_eq_cellProcess (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam) :
    cell α x y ζ u = cellProcess α (initialSize α x y ζ u) (y u) (ζ u) := by
  cases u <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_cell_initial_size (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) :
    Measurable (fun w => initialSize α x (ξ w) (ζ w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    change Measurable (fun w => negJumpSize (cell α x (ξ w) (ζ w) u) j)
    simp only [cell_age_eq_cellProcess]
    exact (measurable_ranked_cellProcess ih (N4.measurable_driverPath (h.isDriver u))
      (h.isDriver u).measurable_lifetime α j).2

theorem measurable_cell_negJumpTime (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) (j : ℕ) :
    Measurable (fun w => negJumpTime (cell α x (ξ w) (ζ w) u) j) := by
  simp only [cell_age_eq_cellProcess]
  exact (measurable_ranked_cellProcess (measurable_cell_initial_size h α x u)
    (N4.measurable_driverPath (h.isDriver u)) (h.isDriver u).measurable_lifetime α j).1

theorem measurable_cell_birthTime (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) :
    Measurable (fun w => birthTime α x (ξ w) (ζ w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    simp only [birthTime]
    exact ih.add (measurable_cell_negJumpTime h α x u j)

theorem measurable_cell_age_eval (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) :
    Measurable (fun z : Ω × ℝ≥0 => cell α x (ξ z.1) (ζ z.1) u z.2) := by
  simp only [cell_age_eq_cellProcess]
  exact measurable_cellProcess_eval ((measurable_cell_initial_size h α x u).comp measurable_fst)
    ((N4.measurable_driverPath (h.isDriver u)).comp measurable_fst)
    ((h.isDriver u).measurable_lifetime.comp measurable_fst) measurable_snd α

/-- At every regular cutoff, a random cell-age observation has a
null-measurable ancestral survival test. -/
theorem nullMeasurableSet_cellRetainedAtAge
    (h : IsCellDriving c ξ ζ μ) {ν : Measure Ω} (α x b : ℝ)
    (hreg : ∀ᵐ w ∂ν, ∀ u, IsCadlag (cell α x (ξ w) (ζ w) u) ∧
      b ∉ rationalPrefixInfima (cell α x (ξ w) (ζ w) u))
    (u : Ulam) {age : Ω → ℝ≥0} (hm : Measurable age) :
    NullMeasurableSet {w | cellRetainedAtAge α x (ξ w) (ζ w) b u (age w)} ν := by
  have H (u : Ulam) (age : Ω → ℝ≥0) (hm : Measurable age) :
      NullMeasurableSet {w | ∀ s ≤ age w, b < cell α x (ξ w) (ζ w) u s} ν := by
    let B := {w | ∃ η > 0, ∀ s ≤ age w, b + η ≤ cell α x (ξ w) (ζ w) u s}
    have hB : MeasurableSet B := measurableSet_has_prefix_margin hm
      (measurable_cell_age_eval h α x u) (fun w t => by
        rw [cell_age_eq_cellProcess]
        exact N26.tendsto_cellProcess_nhdsGT ((h.isDriver u).cadlag w) t) b
    refine hB.nullMeasurableSet.congr ?_
    filter_upwards [hreg] with w hw
    apply propext
    refine ⟨fun ⟨η, hη, hg⟩ s hs => (lt_add_of_pos_right _ hη).trans_le (hg s hs), fun hs => ?_⟩
    exact (prefix_gap_of_not_mem_rationalPrefixInfima (hw u).1 (hw u).2 (hs _ le_rfl).ne').resolve_right
      (fun ⟨s, hst, hlt⟩ => hlt.not_ge (hs s hst).le)
  induction u generalizing age with
  | nil => exact H [] age hm
  | cons j u ih =>
    exact (H (j :: u) age hm).inter (ih ((measurable_cell_negJumpTime h α x u j).ennreal_toNNReal))

local instance : MeasurableSpace (List Ulam) := ⊤
local instance : DiscreteMeasurableSpace (List Ulam) := ⟨fun _ => trivial⟩

private theorem aemeasurable_retained_birth_word
    (h : IsCellDriving c ξ ζ μ) {ν : Measure Ω} (α x b : ℝ)
    (hreg : ∀ᵐ w ∂ν, ∀ u, IsCadlag (cell α x (ξ w) (ζ w) u) ∧
      b ∉ rationalPrefixInfima (cell α x (ξ w) (ζ w) u))
    (t : ℝ≥0) (hfin : ∀ᵐ w ∂ν, (retainedBirths α x b (ξ w) (ζ w) t).Finite) :
    AEMeasurable (fun w => retainedBirthHistory α x b (ξ w) (ζ w) t) ν := by
  let R (w : Ω) (u v : Ulam) := birthKey α x (ξ w) (ζ w) u ≤ birthKey α x (ξ w) (ζ w) v
  have hR (u v : Ulam) : MeasurableSet {w | R w u v} := by
    let B (u : Ulam) (w : Ω) := birthTime α x (ξ w) (ζ w) u
    have H (u : Ulam) : Measurable (B u) := measurable_cell_birthTime h α x u
    have he : {w | R w u v} = {w | B u w < B v w} ∪
        ({w | B u w = B v w} ∩ {w : Ω | Encodable.encode u ≤ Encodable.encode v}) := by
      ext w
      exact Prod.Lex.toLex_le_toLex
    rw [he]
    exact (measurableSet_lt (H u) (H v)).union
      ((measurableSet_eq_fun (H u) (H v)).inter (MeasurableSet.const _))
  have hs (l : List Ulam) : MeasurableSet {w | l.Pairwise (R w)} := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have he : {w | (u :: l).Pairwise (R w)} =
          {w | l.Pairwise (R w)} ∩ ⋂ v : {v // v ∈ l}, {w | R w u v.val} := by
        ext w
        simp only [mem_ofPred_eq, List.pairwise_cons, mem_inter_iff, mem_iInter, Subtype.forall]
        exact and_comm
      rw [he]
      exact ih.inter (MeasurableSet.iInter fun v => hR _ _)
  have hkeep (u : Ulam) : NullMeasurableSet {w | u ∈ retainedBirths α x b (ξ w) (ζ w) t} ν := by
    have H : {w | u ∈ retainedBirths α x b (ξ w) (ζ w) t} =
        {w : Ω | u ≠ []} ∩ ({w | birthTime α x (ξ w) (ζ w) u ≤ (t : ℝ≥0∞)} ∩
          {w | cellRetainedAtAge α x (ξ w) (ζ w) b u 0}) := by
      ext w
      exact Iff.rfl
    rw [H]
    exact (MeasurableSet.const _).nullMeasurableSet.inter
      ((measurableSet_le (measurable_cell_birthTime h α x u) measurable_const).nullMeasurableSet.inter
        (nullMeasurableSet_cellRetainedAtAge h α x b hreg u measurable_const))
  apply aemeasurable_to_countable'
  intro l
  let B := {w | l.Nodup ∧ l.Pairwise (R w) ∧ ∀ u, u ∈ l ↔ u ∈ retainedBirths α x b (ξ w) (ζ w) t}
  have hm : NullMeasurableSet B ν := by
    have hmem : {w | ∀ u, u ∈ l ↔ u ∈ retainedBirths α x b (ξ w) (ζ w) t} =
        ⋂ u : Ulam, if u ∈ l then {w | u ∈ retainedBirths α x b (ξ w) (ζ w) t} else
          {w | u ∈ retainedBirths α x b (ξ w) (ζ w) t}ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun u => by by_cases hu : u ∈ l <;> simp [hu]
    change NullMeasurableSet ({w : Ω | l.Nodup} ∩ ({w | l.Pairwise (R w)} ∩
      {w | ∀ u, u ∈ l ↔ u ∈ retainedBirths α x b (ξ w) (ζ w) t})) ν
    rw [hmem]
    exact (MeasurableSet.const _).nullMeasurableSet.inter ((hs l).nullMeasurableSet.inter
      (MeasurableSet.iInter fun u => by split <;> first | exact hkeep u | exact (hkeep u).compl))
  refine hm.congr ?_
  filter_upwards [hfin] with w hw
  change _ = (retainedBirthHistory α x b (ξ w) (ζ w) t = l)
  apply propext
  constructor
  · intro ⟨hn, hs, hm⟩
    exact (eq_retainedBirthHistory_of_spec hw l hn hs hm).symm
  · rintro rfl
    exact ⟨retainedBirthHistory_nodup .., retainedBirthHistory_pairwise ..,
      mem_retainedBirthHistory hw⟩

/-- Finite binary cell observations carry their actual evaluation
measurability and càdlàg paths at each regular cutoff. -/
theorem aePath_cellBinaryReadout_at_regular_cutoff
    (h : IsCellDriving c ξ ζ μ) {ν : Measure Ω} (α x b : ℝ)
    (hreg : ∀ᵐ w ∂ν, ∀ u, IsCadlag (cell α x (ξ w) (ζ w) u) ∧
      b ∉ rationalPrefixInfima (cell α x (ξ w) (ζ w) u))
    (hfin : ∀ᵐ w ∂ν, ∀ T, (retainedBirths α x b (ξ w) (ζ w) T).Finite)
    (hcad : ∀ᵐ w ∂ν, ∀ u, IsCadlag (cellAt α x (ξ w) (ζ w) u))
    (F : Finset (List Bool)) :
    AEPath ν (fun w t (a : F) => cellBinaryReadout α x b (ξ w) (ζ w) t a.val) := by
  refine ⟨fun t => AEMeasurable.of_eval (fun a => ?_), ?_⟩
  · let birthWord (w : Ω) := retainedBirthHistory α x b (ξ w) (ζ w) t
    let X (w : Ω) := retainedCellAt α x b (ξ w) (ζ w) t
    have hm := aemeasurable_retained_birth_word h α x b hreg t (hfin.mono fun _ hw => hw t)
    have hX : AEMeasurable X ν := by
      apply AEMeasurable.of_eval
      intro u
      let age (w : Ω) := t - (birthTime α x (ξ w) (ζ w) u).toNNReal
      have ha : Measurable age := measurable_const.sub (measurable_cell_birthTime h α x u).ennreal_toNNReal
      obtain ⟨S, hS, he⟩ := nullMeasurableSet_cellRetainedAtAge h α x b hreg u ha
      have hM : Measurable (fun w : Ω => if w ∈ S then cellAt α x (ξ w) (ζ w) u t else (0 : ℝ)) :=
        (measurable_cellAt h α x u t).ite hS measurable_const
      refine hM.aemeasurable.congr ?_
      filter_upwards [he] with w hw
      have hew : cellRetainedAtAge α x (ξ w) (ζ w) b u (age w) ↔ w ∈ S := hw.to_iff
      change (if w ∈ S then _ else _) = (if cellRetainedAtAge α x (ξ w) (ζ w) b u (age w) then _ else _)
      by_cases hw' : w ∈ S
      · rw [ite_eq_left hw', ite_eq_left (hew.mpr hw')]
      · rw [ite_eq_right hw', ite_eq_right (fun hs => hw' (hew.mp hs))]
    have hread : Measurable (fun w : (Ulam → ℝ) × List Ulam => readBirthWord w.2 w.1 a.val) := by
      apply measurable_from_prod_countable_left
      intro l
      by_cases h : ∃ u : (insert [] l.toFinset : Finset Ulam),
          l.foldl extendBirthAddress (fun _ => []) u.val = a.val
      · simpa only [readBirthWord, dite_eq_left h] using
          (measurable_pi_apply h.choose.val : Measurable fun x : Ulam → ℝ => x h.choose.val)
      · simpa only [readBirthWord, dite_eq_right h] using
          (measurable_const : Measurable fun _ : Ulam → ℝ => (0 : ℝ))
    simpa only [X, birthWord, Function.comp_def, cellBinaryReadout_eq_readBirthWord] using
      hread.comp_aemeasurable (hX.prodMk hm)
  · filter_upwards [hfin, hcad] with w hf hc
    have H := fun a : F => isCadlag_cellBinaryReadout (fun u => (h.isDriver u).cadlag w) hc hf a.val
    constructor
    · intro t
      exact continuousWithinAt_pi.mpr fun a => (H a).isRightContinuous t
    · intro t
      exact ⟨fun a => Function.leftLim (fun s => cellBinaryReadout α x b (ξ w) (ζ w) s a.val) t,
        tendsto_pi_nhds.mpr fun a => (H a).tendsto_nhdsLT_leftLim t⟩

end GrowthFragmentationMartingales.T68R
