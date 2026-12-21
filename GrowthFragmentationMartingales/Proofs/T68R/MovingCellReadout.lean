/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RawRestartRegular
public import GrowthFragmentationMartingales.Proofs.T68R.JoinedRestartPaths

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open N6

/-- A raw unit tree and a cutoff at which its binary paths are regular. -/
abbrev RegularUnitTree (α : ℝ) := {z : DrivingArray × ℝ // RawUnitGood α z.2 z.1}

private theorem measurableSet_regularUnitTree_retained
    (α : ℝ) (u : Ulam) {age : RegularUnitTree α → ℝ≥0} (hm : Measurable age) :
    MeasurableSet {w | cellRetainedAtAge α 1 (fun v => (w.val.1 v).1.1)
      (fun v => (w.val.1 v).2) w.val.2 u (age w)} := by
  have H (u : Ulam) (age : RegularUnitTree α → ℝ≥0) (hm : Measurable age) :
      MeasurableSet {w | ∀ s ≤ age w, w.val.2 <
        cell α 1 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) u s} := by
    have he : {w : RegularUnitTree α | ∀ s ≤ age w, w.val.2 <
        cell α 1 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) u s} =
        {w | ∃ η > 0, ∀ s ≤ age w, w.val.2 + η ≤
          cell α 1 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) u s} := by
      ext w
      exact ⟨fun hs => (prefix_gap_of_not_mem_rationalPrefixInfima
        (w.property.1 u).1 (w.property.1 u).2 (hs _ le_rfl).ne').resolve_right
          (fun ⟨s, hst, hlt⟩ => hlt.not_ge (hs s hst).le),
        fun ⟨η, hη, hg⟩ s hs => (lt_add_of_pos_right _ hη).trans_le (hg s hs)⟩
    rw [he]
    exact measurableSet_has_prefix_margin_at_cutoff hm
      ((measurable_raw_cellEval_joint α u).comp
        ((measurable_subtype_coe.fst.comp measurable_fst).prodMk measurable_snd))
      (fun w => (w.property.1 u).1.isRightContinuous) measurable_subtype_coe.snd
  induction u generalizing age with
  | nil => exact H [] age hm
  | cons j u ih =>
    exact (H (j :: u) age hm).inter
      (ih (((measurable_raw_cellNegJumpTime α u j).comp measurable_subtype_coe.fst).ennreal_toNNReal))

local instance : MeasurableSpace (List Ulam) := ⊤
local instance : DiscreteMeasurableSpace (List Ulam) := ⟨fun _ => trivial⟩

private theorem measurable_regularUnitTree_birthWord (α : ℝ) (t : ℝ≥0) :
    Measurable (fun w : RegularUnitTree α =>
      retainedBirthHistory α 1 w.val.2 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) t) := by
  let T (u : Ulam) (w : RegularUnitTree α) := birthTime α 1
    (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) u
  let R (w : RegularUnitTree α) (u v : Ulam) := birthKey α 1
    (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) u ≤
    birthKey α 1 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) v
  let B (w : RegularUnitTree α) :=
    retainedBirths α 1 w.val.2 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) t
  have hb (u : Ulam) : Measurable (T u) :=
    (measurable_raw_birthTime α u).comp measurable_subtype_coe.fst
  have hR (u v : Ulam) : MeasurableSet {w | R w u v} := by
    have he : {w | R w u v} = {w | T u w < T v w} ∪
        ({w | T u w = T v w} ∩ {w : RegularUnitTree α | Encodable.encode u ≤ Encodable.encode v}) := by
      ext w
      exact Prod.Lex.toLex_le_toLex
    rw [he]
    exact (measurableSet_lt (hb u) (hb v)).union
      ((measurableSet_eq_fun (hb u) (hb v)).inter (MeasurableSet.const _))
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
  have hkeep (u : Ulam) : MeasurableSet {w | u ∈ B w} :=
    (MeasurableSet.const (u ≠ [])).inter ((measurableSet_le (hb u) measurable_const).inter
      (measurableSet_regularUnitTree_retained α u (age := fun _ => 0) measurable_const))
  apply measurable_to_countable'
  intro l
  have he : {w : RegularUnitTree α |
      retainedBirthHistory α 1 w.val.2 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) t = l} =
      {w | l.Nodup} ∩ ({w | l.Pairwise (R w)} ∩
        ⋂ u : Ulam, if u ∈ l then {w | u ∈ B w} else {w | u ∈ B w}ᶜ) := by
    ext w
    have hfin : (B w).Finite := finite_retainedBirths (w.property.2.subset
      fun _ ⟨s, _, hlt⟩ => ⟨s, hlt⟩)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    have H (u : Ulam) : (w ∈ if u ∈ l then {w | u ∈ B w} else {w | u ∈ B w}ᶜ) ↔
        (u ∈ l ↔ u ∈ B w) := by by_cases hu : u ∈ l <;> simp [hu]
    simp only [H]
    constructor
    · rintro rfl
      exact ⟨retainedBirthHistory_nodup .., retainedBirthHistory_pairwise .., mem_retainedBirthHistory hfin⟩
    · rintro ⟨hn, hp, hm⟩
      exact (eq_retainedBirthHistory_of_spec hfin l hn hp hm).symm
  change MeasurableSet {w : RegularUnitTree α |
    retainedBirthHistory α 1 w.val.2 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) t = l}
  rw [he]
  exact (MeasurableSet.const _).inter ((hs l).inter
    (MeasurableSet.iInter fun u => by split <;> first | exact hkeep u | exact (hkeep u).compl))

/-- The restarted unit-tree path is measurable jointly in the driver
array and inherited cutoff on their regular set. -/
theorem measurable_regularUnitTree_binaryReadout
    (α : ℝ) (t : ℝ≥0) (a : List Bool) :
    Measurable (fun w : RegularUnitTree α =>
      cellBinaryReadout α 1 w.val.2 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) t a) := by
  let X (w : RegularUnitTree α) :=
    retainedCellAt α 1 w.val.2 (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) t
  have hX : Measurable X := by
    apply Measurable.of_eval
    intro u
    let age (w : RegularUnitTree α) := t - (birthTime α 1
      (fun v => (w.val.1 v).1.1) (fun v => (w.val.1 v).2) u).toNNReal
    have ha : Measurable age :=
      measurable_const.sub ((measurable_raw_birthTime α u).comp measurable_subtype_coe.fst).ennreal_toNNReal
    exact ((measurable_raw_cellAtEval α u t).comp measurable_subtype_coe.fst).ite
      (measurableSet_regularUnitTree_retained α u ha) measurable_const
  have hread : Measurable (fun w : (Ulam → ℝ) × List Ulam => readBirthWord w.2 w.1 a) := by
    apply measurable_from_prod_countable_left
    intro l
    by_cases h : ∃ u : (insert [] l.toFinset : Finset Ulam),
        l.foldl extendBirthAddress (fun _ => []) u.val = a
    · simpa only [readBirthWord, dite_eq_left h] using
        (measurable_pi_apply h.choose.val : Measurable fun x : Ulam → ℝ => x h.choose.val)
    · simpa only [readBirthWord, dite_eq_right h] using
        (measurable_const : Measurable fun _ : Ulam → ℝ => (0 : ℝ))
  simpa only [X, Function.comp_def, cellBinaryReadout_eq_readBirthWord] using
    hread.comp (hX.prodMk (measurable_regularUnitTree_birthWord α t))

/-- The restarted unit-tree path at a regular cutoff in a fixed external clock. -/
@[expose] noncomputable def regularUnitTreePath (α : ℝ) (speed : ℝ≥0) (D : ℕ)
    (w : RegularUnitTree α) : CadlagPath (cutoffAddresses D → ℝ) :=
  ⟨fun t a => cellBinaryReadout α 1 w.val.2 (fun v => (w.val.1 v).1.1)
    (fun v => (w.val.1 v).2) (speed * t) a.val, by
    have H (a : cutoffAddresses D) := isCadlag_cellBinaryReadout
      (fun u => (w.val.1 u).1.2) (fun u => isCadlag_rawCellAt_of_age α w.val.1 u (w.property.1 u).1)
      (fun _ => finite_retainedBirths (w.property.2.subset fun _ ⟨s, _, hlt⟩ => ⟨s, hlt⟩)) a.val
    have C : IsCadlag (fun t (a : cutoffAddresses D) =>
        cellBinaryReadout α 1 w.val.2 (fun v => (w.val.1 v).1.1)
          (fun v => (w.val.1 v).2) t a.val) :=
      ⟨fun t => continuousWithinAt_pi.mpr fun a => (H a).isRightContinuous t,
        fun t => ⟨_, tendsto_pi_nhds.mpr fun a => (H a).tendsto_nhdsLT_leftLim t⟩⟩
    exact isCadlag_mul_time C speed⟩

theorem measurable_regularUnitTreePath (α : ℝ) (speed : ℝ≥0) (D : ℕ) :
    Measurable (regularUnitTreePath α speed D) := by
  apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro a
  exact measurable_regularUnitTree_binaryReadout α _ a.val

@[expose] noncomputable def movingUnitTreePath (α : ℝ) (speed : ℝ≥0) (D : ℕ)
    (w : DrivingArray × ℝ) : CadlagPath (cutoffAddresses D → ℝ) :=
  if h : RawUnitGood α w.2 w.1 then regularUnitTreePath α speed D ⟨w, h⟩
  else ⟨0, IsCadlag.const⟩

theorem measurable_movingUnitTreePath (α : ℝ) (speed : ℝ≥0) (D : ℕ) :
    Measurable (movingUnitTreePath α speed D) :=
  (measurable_regularUnitTreePath α speed D).dite measurable_const (measurableSet_rawUnitGood α)

/-- The Borel version of the unit-tree observation is chronological
almost surely away from a single countable exceptional set. -/
theorem exists_countable_badCutoffs_rawUnitGood
    (α : ℝ) (M : Measure DrivingArray) [IsFiniteMeasure M]
    (hM : ∀ᵐ A ∂M, (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
      ∀ b > (0 : ℝ), {u : Ulam | ∃ t, b < cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t}.Finite) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b > (0 : ℝ), b ∉ B → ∀ᵐ A ∂M, RawUnitGood α b A := by
  obtain ⟨B, hB, h⟩ := exists_countable_badWatchCutoffs
    (fun u t => measurable_raw_cellEval α u t) (hM.mono fun _ h => h.1)
  refine ⟨B, hB, fun b hb hn => ?_⟩
  filter_upwards [h b hn, hM] with A hA hM
  exact ⟨fun u => ⟨hM.1 u, (hA u).1⟩, hM.2 b hb⟩

end GrowthFragmentationMartingales.T68R
