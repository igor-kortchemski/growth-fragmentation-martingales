/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedSiblingLaw
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeProgress

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.T68 GrowthFragmentationMartingales.T68R
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open InfBoltzmann (origin_vertex_iterate internalVertexSet_iff_glued vertexCycle_exists_pow)

private theorem origin_internal_of_history_iso {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (F : Frontier e) (G : Frontier s) {f : m.Dart → u.Dart} (hf : IsIso f e s)
    {d : m.Dart} (hd : m.origin d ∈ internalVertexSet e) :
    u.origin (f d) ∈ internalVertexSet s ∧
      ∀ a, m.origin a = m.origin d → u.origin (f a) = u.origin (f d) := by
  have ha (k : ℕ) : IsGlued e (m.vertex^[k] d) :=
    internalVertexSet_iff_glued.mp hd _ (origin_vertex_iterate m.toRootedMap d k)
  have he (k : ℕ) : f (m.vertex^[k] d) = u.vertex^[k] (f d) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      let z := m.vertex^[k] d
      have hno : ∀ c ∈ e.holes, m.edge z ∉ c :=
        fun c hc hm => (ha k).2.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩)
      change f (m.vertex z) = u.vertex (f z)
      rw [vertex_eq_face_edge, vertex_eq_face_edge, hf.face _ (F.valid.edge_mem_of_no_hole (ha k).1 hno),
        hf.edge _ (ha k).1 hno]
  constructor
  · apply internalVertexSet_iff_glued.mpr
    intro z hz
    obtain ⟨k, rfl⟩ := vertexCycle_exists_pow hz.symm
    rw [← he]
    exact (isGlued_iff G (hf.bijOn.mapsTo (ha k).1)).mpr
      ((cross_allowed_iff hf F.valid (ha k).1).mpr (ha k).2.2)
  · intro z hz
    obtain ⟨k, rfl⟩ := vertexCycle_exists_pow hz.symm
    rw [he, origin_vertex_iterate]

private theorem inverse_history_iso_on_sides {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (F : Frontier e) (G : Frontier s) {f : m.Dart → u.Dart} (hf : IsIso f e s) :
    ∃ g, IsIso g s e ∧ LeftInvOn g f e.sides := by
  obtain ⟨g, hg⟩ := same_symm F.valid G.valid ⟨f, hf⟩
  have hI : IsIso id e e := by
    refine ⟨Set.bijOn_id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    have he : across (id : m.Dart → m.Dart) = id := funext m.edge_edge
    simp [he]
  exact ⟨g, hg, F.isIso_eqOn (isIso_comp F.valid hf hg) hI⟩

/-- After absorption the stopped history records an internal vertex
and the two ordinary continuation slots. -/
abbrev AbsorbedSiblingCylinder (l cutoff : ℕ) (a : List Bool) :=
  {E : Set PMap // ∃ (x : allMapClasses l) (n k : ℕ) (d : (Quotient.out x.val).Dart),
    let m := Quotient.out x.val
    SiblingContinuationStop cutoff a m n k ∧ m.origin d ∈ internalVertexSet (layerAlgorithm.explore m n) ∧
    E = {u | Finite u.map.Dart ∧ pointAtRevealedSide layerAlgorithm n d u}}

instance (l cutoff : ℕ) (a : List Bool) : Countable (AbsorbedSiblingCylinder l cutoff a) := by
  let : Countable (allMapClasses l) := countable_allMapClasses l
  let (x : allMapClasses l) : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  let Q := Σ x : allMapClasses l, ℕ × (Quotient.out x.val).Dart
  let F (p : Q) := {u | Finite u.map.Dart ∧ pointAtRevealedSide layerAlgorithm p.2.1 p.2.2 u}
  refine ((countable_range F).mono ?_).to_subtype
  rintro E ⟨x, n, _, d, _, _, hE⟩
  exact ⟨⟨x, n, d⟩, hE.symm⟩

instance (l cutoff : ℕ) (a : List Bool) : MeasurableSpace (AbsorbedSiblingCylinder l cutoff a) := ⊤

instance (l cutoff : ℕ) (a : List Bool) : DiscreteMeasurableSpace (AbsorbedSiblingCylinder l cutoff a) :=
  ⟨fun _ => trivial⟩

private theorem eq_of_mem_absorbedSiblingCylinder {l cutoff : ℕ} {a : List Bool}
    {E E' : AbsorbedSiblingCylinder l cutoff a} {u : PMap} (hE : u ∈ E.val) (hE' : u ∈ E'.val) :
    E = E' := by
  obtain ⟨x, n, k, d, hs, hd, he⟩ := E.property
  obtain ⟨y, n', k', d', hs', hd', he'⟩ := E'.property
  let m := Quotient.out x.val
  let m' := Quotient.out y.val
  let : Finite m.Dart := allMapClasses_out_finite x
  let : Finite m'.Dart := allMapClasses_out_finite y
  rw [he] at hE
  rw [he'] at hE'
  obtain ⟨hu, f, hf, hpt⟩ := hE
  obtain ⟨_, f', hf', hpt'⟩ := hE'
  let : Finite u.map.Dart := hu
  have ht := siblingContinuationStop_time_unique
    ((siblingContinuationStop_iff_of_finite_history ⟨f, hf⟩).mp hs)
    ((siblingContinuationStop_iff_of_finite_history ⟨f', hf'⟩).mp hs')
  subst n'
  let F (v : BMap) [Finite v.Dart] := frontier_of_reachable (perimeter_pos v) (explore_reachable layerAlgorithm v n)
  have hds := (internalVertexSet_iff_glued.mp hd d rfl).1
  have hds' := (internalVertexSet_iff_glued.mp hd' d' rfl).1
  obtain ⟨g, hg, hgf⟩ := inverse_history_iso_on_sides (F m) (F u.map) hf
  obtain ⟨g', hg', hgf'⟩ := inverse_history_iso_on_sides (F m') (F u.map) hf'
  have hu' := (origin_internal_of_history_iso (F m) (F u.map) hf hd).1
  apply Subtype.ext
  rw [he, he']
  ext w
  constructor
  · rintro ⟨hw, v, hv, hwt⟩
    let : Finite w.map.Dart := hw
    have hg₀ := isIso_comp (F u.map).valid hg hv
    have hor := (origin_internal_of_history_iso (F u.map) (F w.map) hg₀ hu').2 (f' d') (hpt'.trans hpt.symm)
    change w.map.origin (v (g (f' d'))) = w.map.origin (v (g (f d))) at hor
    rw [hgf hds, hwt] at hor
    exact ⟨hw, (v ∘ g) ∘ f', isIso_comp (F m').valid hf' hg₀, hor⟩
  · rintro ⟨hw, v, hv, hwt⟩
    let : Finite w.map.Dart := hw
    have hg₀ := isIso_comp (F u.map).valid hg' hv
    have hor := (origin_internal_of_history_iso (F u.map) (F w.map) hg₀ hu').2 (f' d') (hpt'.trans hpt.symm)
    change w.map.origin (v (g' (f' d'))) = w.map.origin (v (g' (f d))) at hor
    rw [hgf' hds', hwt] at hor
    exact ⟨hw, (v ∘ g') ∘ f, isIso_comp (F m).valid hf hg₀, hor.symm⟩

/-- Select the actual stopped history and revealed point when the two
siblings continue after pointed absorption. -/
theorem exists_measurable_absorbedSibling_code (q : ℕ → NNReal) (l cutoff : ℕ) (a : List Bool) :
    ∃ H : PMap → Unit ⊕ AbsorbedSiblingCylinder l cutoff a, Measurable H ∧
      ∀ᵐ u ∂pointedBoltzmannLaw q l, (∀ E, H u = Sum.inr E ↔ u ∈ E.val) ∧
        (H u ≠ Sum.inl () ↔
          ∃ n k, SiblingContinuationStop cutoff a u.map n k ∧
            u.pt ∈ internalVertexSet (layerAlgorithm.explore u.map n)) := by
  let C := AbsorbedSiblingCylinder l cutoff a
  let H (u : PMap) : Unit ⊕ C := if h : ∃ E : C, u ∈ E.val then Sum.inr h.choose else Sum.inl ()
  have hH (u : PMap) (E : C) : H u = Sum.inr E ↔ u ∈ E.val := by
    by_cases h : ∃ F : C, u ∈ F.val
    · simp only [H, dite_eq_left h, Sum.inr.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, fun he => eq_of_mem_absorbedSiblingCylinder h.choose_spec he⟩
    · simp only [H, dite_eq_right h, Sum.inl_ne_inr, false_iff]
      exact fun he => h ⟨E, he⟩
  refine ⟨H, fun _ _ => trivial, ?_⟩
  filter_upwards [ae_pointedBoltzmann_finiteDart q l, ae_pointedBoltzmann_perimeter q l] with u hu hp
  let : Finite u.map.Dart := hu
  refine ⟨hH u, ?_⟩
  constructor
  · intro hn
    obtain ⟨E, he⟩ : ∃ E : C, H u = Sum.inr E := by
      cases h : H u with
      | inl z => cases z; exact (hn h).elim
      | inr E => exact ⟨E, rfl⟩
    have hmem := (hH u E).mp he
    obtain ⟨x, n, k, d, hs, hd, hE⟩ := E.property
    rw [hE] at hmem
    obtain ⟨_, f, hf, hpt⟩ := hmem
    let m := Quotient.out x.val
    let : Finite m.Dart := allMapClasses_out_finite x
    let F (v : BMap) [Finite v.Dart] := frontier_of_reachable (perimeter_pos v) (explore_reachable layerAlgorithm v n)
    exact ⟨n, k, (siblingContinuationStop_iff_of_finite_history ⟨f, hf⟩).mp hs,
      hpt ▸ (origin_internal_of_history_iso (F m) (F u.map) hf hd).1⟩
  · rintro ⟨n, k, hs, hpt⟩
    obtain ⟨x, h⟩ := P66.exists_perimeter_class_explore_same layerAlgorithm u.map
      (finite_hasFiniteApproximants u.map) hp n
    obtain ⟨d, hds, f, hf, hd⟩ := exists_pointAtRevealedSide_of_internal layerAlgorithm h hpt
    let m := Quotient.out x.val
    let : Finite m.Dart := allMapClasses_out_finite x
    let F (v : BMap) [Finite v.Dart] := frontier_of_reachable (perimeter_pos v) (explore_reachable layerAlgorithm v n)
    obtain ⟨g, hg, hgf⟩ := inverse_history_iso_on_sides (F m) (F u.map) hf
    have hdi := (origin_internal_of_history_iso (F u.map) (F m) hg (hd.symm ▸ hpt)).1
    rw [hgf hds] at hdi
    let E : C := ⟨{v | Finite v.map.Dart ∧ pointAtRevealedSide layerAlgorithm n d v},
      x, n, k, d, (siblingContinuationStop_iff_of_finite_history h).mpr hs, hdi, rfl⟩
    rw [(hH u E).mpr ⟨hu, f, hf, hd⟩]
    exact Sum.inr_ne_inl

/-- Once a point has been revealed, both selected sibling
continuations have the ordinary law on that absorbed cylinder. -/
theorem measure_absorbedSibling_ambient_rectangle_with_prefix
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} {a : List Bool} (E : AbsorbedSiblingCylinder l cutoff a) :
    ∃ (p : Bool → ℕ) (restore : Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      ∃ (r n : ℕ) (prefixPath : Bool → ℕ → List Bool → ℝ),
      (∀ u ∈ E.val, FirstSettled u.map r n) ∧
      (∀ b, restore b = restoreRestartPrefix r (prefixPath b)) ∧
      (∀ b, 0 < p b) ∧ (∀ b, Measurable (restore b)) ∧
      (∀ u ∈ E.val, ∀ b, p b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      ∀ (C : Bool → Set RetainedMarkedReadout), (∀ b, MeasurableSet (C b)) →
      pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ C b} =
        pointedBoltzmannLaw q l E.val * ∏ b,
          ((boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout l cutoff)) (restore b ⁻¹' C b) := by
  obtain ⟨x, n, k, d, hs, hd, he⟩ := E.property
  let m := Quotient.out x.val
  let : Finite m.Dart := allMapClasses_out_finite x
  have hp : m.perimeter = 2*l := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hj⟩ : mapClasses l j)).2.1
  obtain ⟨G⟩ := nonempty_siblingRestartGeometry hs
  have hds := (internalVertexSet_iff_glued.mp hd d rfl).1
  let r := G.height + 1
  let p (b : Bool) := (layerAlgorithm.explore m n).holes[(G.slot b).val].length / 2
  have hpos (b : Bool) : 0 < p b := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem (G.slot b).isLt)
  let R (b : Bool) := restoreRestartPrefix r (fun h v => retainedLabelAt l cutoff h m ((a ++ [b]) ++ v))
  refine ⟨p, R, r, n, (fun b h v => retainedLabelAt l cutoff h m ((a ++ [b]) ++ v)),
    ?_, fun _ => rfl, hpos, fun _ => measurable_restoreRestartPrefix _ _, ?_, ?_⟩
  · intro u hu
    rw [he] at hu
    obtain ⟨_, f, hf, _⟩ := hu
    exact (firstSettled_iff_of_same ⟨f, hf⟩).mp G.settled
  · intro u hu b
    rw [he] at hu
    obtain ⟨_, f, hf, _⟩ := hu
    exact (siblingContinuationHalfPerim_eq_of_geometry G hs ⟨f, hf⟩ b).symm
  intro C hC
  let D (b : Bool) := R b ⁻¹' C b
  have hD (b) : MeasurableSet (D b) := measurable_restoreRestartPrefix _ _ (hC b)
  let A := {u : PMap | pointAtRevealedSide layerAlgorithm n d u}
  have hA : E.val =ᵐ[pointedBoltzmannLaw q l] A := by
    filter_upwards [ae_pointedBoltzmann_finiteDart q l] with u hu
    rw [he]
    exact propext ⟨And.right, fun h => ⟨hu, h⟩⟩
  have heq : pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0
      (a ++ [b]) u.map ∈ C b} = pointedBoltzmannLaw q l {u | u ∈ A ∧ ∀ b,
        retainedMarkedReadout l cutoff n r (a ++ [b]) u.map ∈ D b} := by
    apply measure_congr
    filter_upwards [hA, ae_pointedBoltzmann_finiteDart q l] with u hu hfin
    let : Finite u.map.Dart := hfin
    apply propext
    change (u ∈ E.val) = (u ∈ A) at hu
    rw [hu]
    refine and_congr_right fun (h : u ∈ A) => ?_
    obtain ⟨f, hf, _⟩ := h
    exact forall_congr' fun b => by
      rw [siblingReadout_eq_restore (l := l) G (finite_hasFiniteApproximants u.map) ⟨f, hf⟩ b]
      rfl
  rw [heq, measure_congr hA]
  exact measure_pointed_revealed_restart_rectangle hq hp hds G.slot (fun b => a ++ [b])
    (fun _ => r) G.address G.level (fun _ => G.settled.2) D hD

/-- The selected cylinder law with the prefix restoration recorded as a
measurable map of the local restart readout. -/
theorem measure_absorbedSibling_ambient_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} {a : List Bool} (E : AbsorbedSiblingCylinder l cutoff a) :
    ∃ (p : Bool → ℕ) (restore : Bool → RetainedMarkedReadout → RetainedMarkedReadout),
      (∀ b, 0 < p b) ∧ (∀ b, Measurable (restore b)) ∧
      (∀ u ∈ E.val, ∀ b, p b = siblingContinuationHalfPerim u.map cutoff a b) ∧
      ∀ (C : Bool → Set RetainedMarkedReadout), (∀ b, MeasurableSet (C b)) →
      pointedBoltzmannLaw q l {u | u ∈ E.val ∧ ∀ b, retainedMarkedReadout l cutoff 0 0 (a ++ [b]) u.map ∈ C b} =
        pointedBoltzmannLaw q l E.val * ∏ b,
          ((boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout l cutoff)) (restore b ⁻¹' C b) := by
  obtain ⟨p, restore, _, _, _, _, _, hp, hm, hperim, hrect⟩ :=
    measure_absorbedSibling_ambient_rectangle_with_prefix hq E
  exact ⟨p, restore, hp, hm, hperim, hrect⟩

end GrowthFragmentationMartingales.T68W
