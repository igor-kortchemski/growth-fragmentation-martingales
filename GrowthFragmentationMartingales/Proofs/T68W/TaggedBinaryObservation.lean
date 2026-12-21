/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellReadoutMeasurable
public import GrowthFragmentationMartingales.Proofs.T42.CellEvalObservation
public import GrowthFragmentationMartingales.Proofs.T42.PopulationObservation
public import GrowthFragmentationMartingales.Proofs.T42.LawTransfer

public section

open Set MeasureTheory
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R N6 N21

private theorem measurable_binary_of_cell_observations
    {W : Type*} [MeasurableSpace W] (α : ℝ) (b x : W → ℝ) (hcut : Measurable b)
    (y : W → Ulam → Path) (ζ : W → Ulam → ℝ≥0∞)
    (he : ∀ u, Measurable (fun z : W × ℝ≥0 => cell α (x z.1) (y z.1) (ζ z.1) u z.2))
    (hB : ∀ u j, Measurable (fun w => negJumpTime (cell α (x w) (y w) (ζ w) u) j))
    (hreg : ∀ w u, IsCadlag (cell α (x w) (y w) (ζ w) u) ∧
      b w ∉ rationalPrefixInfima (cell α (x w) (y w) (ζ w) u))
    (hfin : ∀ w t, (retainedBirths α (x w) (b w) (y w) (ζ w) t).Finite)
    (t : ℝ≥0) (a : List Bool) :
    Measurable (fun w => cellBinaryReadout α (x w) (b w) (y w) (ζ w) t a) := by
  let B (u : Ulam) (w : W) := birthTime α (x w) (y w) (ζ w) u
  have hb (u : Ulam) : Measurable (B u) := by
    induction u with
    | nil => exact measurable_const
    | cons j u ih => exact ih.add (hB u j)
  have hm (u : Ulam) (age : W → ℝ≥0) (ha : Measurable age) :
      MeasurableSet {w | ∀ s ≤ age w, b w < cell α (x w) (y w) (ζ w) u s} := by
    let f (w : W) := cell α (x w) (y w) (ζ w) u
    have hf : Measurable (fun z : W × ℝ≥0 => f z.1 z.2 - b z.1) :=
      (he u).sub (hcut.comp measurable_fst)
    have hrc (w : W) : IsRightContinuous (fun s => f w s - b w) :=
      fun t => ((hreg w u).1.isRightContinuous t).sub_const (b w)
    have H := measurableSet_has_prefix_margin ha hf hrc 0
    simp only [zero_add, le_sub_iff_add_le] at H
    have hgap (w : W) : (∃ η > 0, ∀ s ≤ age w, η + b w ≤ f w s) ↔ (∀ s ≤ age w, b w < f w s) := by
      simp only [add_comm _ (b w)]
      refine ⟨fun ⟨η, hη, h⟩ s hs => (lt_add_of_pos_right _ hη).trans_le (h s hs), fun hs => ?_⟩
      exact (prefix_gap_of_not_mem_rationalPrefixInfima (hreg w u).1 (hreg w u).2 (hs _ le_rfl).ne').resolve_right
        (fun ⟨s, hst, hlt⟩ => hlt.not_ge (hs s hst).le)
    rwa [Set.ext hgap] at H
  have hr (u : Ulam) (age : W → ℝ≥0) (ha : Measurable age) :
      MeasurableSet {w | cellRetainedAtAge α (x w) (y w) (ζ w) (b w) u (age w)} := by
    induction u generalizing age with
    | nil => exact hm [] age ha
    | cons j u ih => exact (hm (j :: u) age ha).inter (ih _ (hB u j).ennreal_toNNReal)
  have hkeep (u : Ulam) : MeasurableSet {w | u ∈ retainedBirths α (x w) (b w) (y w) (ζ w) t} :=
    (MeasurableSet.const _).inter ((measurableSet_le (hb u) measurable_const).inter
      (hr u (fun _ => 0) measurable_const))
  let R (w : W) (u v : Ulam) := birthKey α (x w) (y w) (ζ w) u ≤ birthKey α (x w) (y w) (ζ w) v
  have hR (u v : Ulam) : MeasurableSet {w | R w u v} := by
    have h : {w | R w u v} = {w | B u w < B v w} ∪
        ({w | B u w = B v w} ∩ {w : W | Encodable.encode u ≤ Encodable.encode v}) :=
      Set.ext fun _ => Prod.Lex.toLex_le_toLex
    rw [h]
    exact (measurableSet_lt (hb u) (hb v)).union
      ((measurableSet_eq_fun (hb u) (hb v)).inter (MeasurableSet.const _))
  have hs (l : List Ulam) : MeasurableSet {w | l.Pairwise (R w)} := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have h : {w | (u :: l).Pairwise (R w)} =
          {w | l.Pairwise (R w)} ∩ ⋂ v : {v // v ∈ l}, {w | R w u v.val} := by
        ext w
        simp only [mem_ofPred_eq, List.pairwise_cons, mem_inter_iff, mem_iInter, Subtype.forall]
        exact and_comm
      rw [h]
      exact ih.inter (MeasurableSet.iInter fun v => hR _ _)
  let : MeasurableSpace (List Ulam) := ⊤
  let : DiscreteMeasurableSpace (List Ulam) := ⟨fun _ => trivial⟩
  let L (w : W) := retainedBirthHistory α (x w) (b w) (y w) (ζ w) t
  have hL : Measurable L := by
    apply measurable_to_countable'
    intro l
    have hh : L ⁻¹' {l} = {w : W | l.Nodup} ∩
        ({w | l.Pairwise (R w)} ∩ ⋂ u : Ulam, if u ∈ l then
          {w | u ∈ retainedBirths α (x w) (b w) (y w) (ζ w) t} else
          {w | u ∈ retainedBirths α (x w) (b w) (y w) (ζ w) t}ᶜ) := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      have hmem (u : Ulam) : (w ∈ if u ∈ l then {w | u ∈ retainedBirths α (x w) (b w) (y w) (ζ w) t}
          else {w | u ∈ retainedBirths α (x w) (b w) (y w) (ζ w) t}ᶜ) ↔
          (u ∈ l ↔ u ∈ retainedBirths α (x w) (b w) (y w) (ζ w) t) := by
        by_cases hu : u ∈ l <;> simp [hu]
      simp_rw [hmem]
      constructor
      · rintro rfl
        exact ⟨retainedBirthHistory_nodup .., retainedBirthHistory_pairwise ..,
          mem_retainedBirthHistory (hfin w t)⟩
      · rintro ⟨hn, hp, hm⟩
        exact (eq_retainedBirthHistory_of_spec (hfin w t) l hn hp hm).symm
    rw [hh]
    exact (MeasurableSet.const _).inter ((hs l).inter
      (MeasurableSet.iInter fun u => by split <;> first | exact hkeep u | exact (hkeep u).compl))
  let X (w : W) (u : Ulam) := retainedCellAt α (x w) (b w) (y w) (ζ w) t u
  have hX : Measurable X := by
    apply Measurable.of_eval
    intro u
    let age (w : W) := t - (B u w).toNNReal
    have ha : Measurable age := measurable_const.sub (hb u).ennreal_toNNReal
    have ht := (he u).comp (measurable_id.prodMk ha)
    have hpos := measurableSet_le (hb u) (measurable_const (a := (t : ℝ≥0∞)))
    exact (ht.ite hpos measurable_const).ite (hr u age ha) measurable_const
  have hread : Measurable (fun w : (Ulam → ℝ) × List Ulam => readBirthWord w.2 w.1 a) := by
    apply measurable_from_prod_countable_left
    intro l
    by_cases h : ∃ u : (insert [] l.toFinset : Finset Ulam),
        l.foldl extendBirthAddress (fun _ => []) u.val = a
    · simpa only [readBirthWord, dite_eq_left h] using
        (measurable_pi_apply h.choose.val : Measurable fun x : Ulam → ℝ => x h.choose.val)
    · simpa only [readBirthWord, dite_eq_right h] using
        (measurable_const : Measurable fun _ : Ulam → ℝ => (0 : ℝ))
  simpa only [X, L, Function.comp_def, cellBinaryReadout_eq_readBirthWord] using
    hread.comp (hX.prodMk hL)

/-- The regular binary readout is a measurable observation of the full
age paths of the cells and the cutoff. The same observation works
for all positive initial masses. -/
theorem exists_cellBinaryReadout_observation_cutoff (α : ℝ) :
    ∃ F : ℝ × (Ulam → Path) → ℝ≥0 → List Bool → ℝ, Measurable F ∧
      ∀ b x y ζ, (∀ u, IsCadlag (y u)) →
        (∀ u, IsCadlag (cell α x y ζ u) ∧ b ∉ rationalPrefixInfima (cell α x y ζ u)) →
        (∀ t, (retainedBirths α x b y ζ t).Finite) →
        F (b, cell α x y ζ) = cellBinaryReadout α x b y ζ := by
  let W := {p : ℝ × ℝ × (Ulam → Path) × (Ulam → ℝ≥0∞) //
    (∀ u, IsCadlag (p.2.2.1 u)) ∧
    (∀ u, IsCadlag (cell α p.2.1 p.2.2.1 p.2.2.2 u) ∧ p.1 ∉ rationalPrefixInfima (cell α p.2.1 p.2.2.1 p.2.2.2 u)) ∧
    (∀ t, (retainedBirths α p.2.1 p.1 p.2.2.1 p.2.2.2 t).Finite)}
  let b (w : W) := w.val.1
  let x (w : W) := w.val.2.1
  let y (w : W) := w.val.2.2.1
  let ζ (w : W) := w.val.2.2.2
  let O (w : W) := cell α (x w) (y w) (ζ w)
  let A (w : W) := (b w, O w)
  let : MeasurableSpace W := (inferInstance : MeasurableSpace (ℝ × (Ulam → Path))).comap A
  have hA : Measurable A := Measurable.of_comap_le le_rfl
  have hb : Measurable b := hA.fst
  have hO : Measurable O := hA.snd
  choose B Z hB _ hrep using exists_ranked_cell_observation α
  obtain ⟨eval, he, heval⟩ := exists_measurable_cellEval_observation
  have hcell (w : W) (u : Ulam) :
      O w u = cellProcess α (initialSize α (x w) (y w) (ζ w) u) (y w u) (ζ w u) := by
    cases u <;> rfl
  have hrel (u : Ulam) (j : ℕ) :
      Measurable (fun w => negJumpTime (O w u) j) := by
    have hEq (w : W) : B j (O w u) = negJumpTime (O w u) j := by
      rw [hcell]
      exact (hrep j _ _ _ (w.property.1 u)).1
    simpa only [Function.comp_def, hEq] using (hB j).comp ((measurable_pi_apply u).comp hO)
  have hEval (u : Ulam) : Measurable (fun p : W × ℝ≥0 => O p.1 u p.2) := by
    have hEq (p : W × ℝ≥0) : eval (O p.1 u, p.2) = O p.1 u p.2 := by
      rw [hcell]
      exact heval _ _ _ _ (p.1.property.1 u) _
    simpa only [Function.comp_def, hEq] using
      he.comp (((measurable_pi_apply u).comp (hO.comp measurable_fst)).prodMk measurable_snd)
  have hf (t : ℝ≥0) (a : List Bool) :
      Measurable (fun w => cellBinaryReadout α (x w) (b w) (y w) (ζ w) t a) :=
    measurable_binary_of_cell_observations α b x hb y ζ hEval hrel
      (fun w => w.property.2.1) (fun w => w.property.2.2) t a
  choose F hF hEq using fun t a => (hf t a).exists_eq_measurable_comp
  refine ⟨fun X t a => F t a X, Measurable.of_eval fun t => Measurable.of_eval (hF t), ?_⟩
  intro b x y ζ hy hreg hfin
  let w : W := ⟨(b, x, y, ζ), hy, hreg, hfin⟩
  funext t a
  exact (congrFun (hEq t a) w).symm

/-- The regular binary readout at a fixed cutoff is a measurable observation
of the full age paths of the cells. -/
theorem exists_cellBinaryReadout_observation (α b : ℝ) :
    ∃ F : (Ulam → Path) → ℝ≥0 → List Bool → ℝ, Measurable F ∧
      ∀ x y ζ, (∀ u, IsCadlag (y u)) →
        (∀ u, IsCadlag (cell α x y ζ u) ∧ b ∉ rationalPrefixInfima (cell α x y ζ u)) →
        (∀ t, (retainedBirths α x b y ζ t).Finite) →
        F (cell α x y ζ) = cellBinaryReadout α x b y ζ := by
  obtain ⟨F, hF, h⟩ := exists_cellBinaryReadout_observation_cutoff α
  exact ⟨fun X => F (b, X), hF.comp (measurable_const.prodMk measurable_id), h b⟩

/-- The joint law of regular binary observations and the leaf is
intrinsic to the genealogical tilt. This applies to the upper law
and to the generational law of the lower-root area tilt. -/
theorem map_tagged_binary_readout_eq_of_isCellDriving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {P' : Measure (Ω' × (ℕ → ℕ))}
    {α x q b : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    (hP : IsTiltedLaw α x ξ ζ μ q P) (hP' : IsTiltedLaw α x ξ' ζ' μ' q P')
    (hreg : ∀ᵐ p ∂P, ∀ u, IsCadlag (cell α x (ξ p.1) (ζ p.1) u) ∧
      b ∉ rationalPrefixInfima (cell α x (ξ p.1) (ζ p.1) u))
    (hreg' : ∀ᵐ p ∂P', ∀ u, IsCadlag (cell α x (ξ' p.1) (ζ' p.1) u) ∧
      b ∉ rationalPrefixInfima (cell α x (ξ' p.1) (ζ' p.1) u))
    (hfin : ∀ᵐ p ∂P, ∀ t, (retainedBirths α x b (ξ p.1) (ζ p.1) t).Finite)
    (hfin' : ∀ᵐ p ∂P', ∀ t, (retainedBirths α x b (ξ' p.1) (ζ' p.1) t).Finite) :
    P.map (fun p => (cellBinaryReadout α x b (ξ p.1) (ζ p.1), p.2)) =
      P'.map (fun p => (cellBinaryReadout α x b (ξ' p.1) (ζ' p.1), p.2)) := by
  obtain ⟨F, hF, hEq⟩ := exists_cellBinaryReadout_observation α b
  let G (p : TaggedCells) := (F p.1, p.2)
  have hG : Measurable G := (hF.comp measurable_fst).prodMk measurable_snd
  have he : (fun p => (cellBinaryReadout α x b (ξ p.1) (ζ p.1), p.2)) =ᵐ[P] G ∘ observe α x ξ ζ := by
    filter_upwards [hreg, hfin] with p hr hf
    exact Prod.ext (hEq x _ _ (fun u => (h.isDriver u).cadlag _) hr hf).symm rfl
  have he' : (fun p => (cellBinaryReadout α x b (ξ' p.1) (ζ' p.1), p.2)) =ᵐ[P'] G ∘ observe α x ξ' ζ' := by
    filter_upwards [hreg', hfin'] with p hr hf
    exact Prod.ext (hEq x _ _ (fun u => (h'.isDriver u).cadlag _) hr hf).symm rfl
  rw [Measure.map_congr he, Measure.map_congr he',
    ← Measure.map_map hG (measurable_observe h α x), ← Measure.map_map hG (measurable_observe h' α x),
    map_taggedCells_eq_of_isCellDriving hx hq hneg h h' hP hP']

end GrowthFragmentationMartingales.T68W
