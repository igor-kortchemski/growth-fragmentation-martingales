/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutDarts

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K5Potential WithHoles
open scoped Classical BigOperators

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap} {c : List m.Dart}

private theorem eq_of_sameCycle {D X : Type*} [Finite D] {σ : Equiv.Perm D}
    {f : D → X} (hf : ∀ a, f (σ a) = f a) {a b : D} (h : σ.SameCycle a b) :
    f a = f b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rwa [pow_succ', Equiv.Perm.mul_apply, hf]

private noncomputable def cutVertexMap [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) :
    (cutRootedMap h hc).Vertex → m.Vertex :=
  Quotient.lift (fun d => m.origin d.val) (fun _ _ hcyc =>
    eq_of_sameCycle (f := fun d : cutDartSet m.toRootedMap c => m.origin d.val)
      (cutVertex_origin h hc) hcyc)

private noncomputable def extendFlow {m : RootedMap} {c : List m.Dart}
    (ω : cutDartSet m c → ℚ) (d : m.Dart) : ℚ := if hd : d ∈ cutDartSet m c then ω ⟨d, hd⟩ else 0

private theorem extendFlow_cut {m : RootedMap} {c : List m.Dart} (ω : cutDartSet m c → ℚ)
    (d : cutDartSet m c) : extendFlow ω d.val = ω d := dite_eq_left d.property

private theorem extendFlow_alternating [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes)
    (ω : alternating (cutRootedMap h hc)) (d : m.Dart) :
    extendFlow ω.val (m.edge d) = -extendFlow ω.val d := by
  by_cases hd : d ∈ cutDartSet m.toRootedMap c
  · exact (extendFlow_cut ω.val (cutEdge h hc ⟨d, hd⟩)).trans
      ((ω.property ⟨d, hd⟩).trans (congrArg Neg.neg (extendFlow_cut ω.val ⟨d, hd⟩)).symm)
  · have he := (cutDartSet_edge h hc d).not.mpr hd
    simp only [extendFlow, dite_eq_right hd, dite_eq_right he, neg_zero]

private theorem extendFlow_divergence [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes)
    (ω : alternating (cutRootedMap h hc)) (hω : divergenceLinear (cutRootedMap h hc) ω = 0) :
    divergenceLinear m.toRootedMap ⟨extendFlow ω.val, extendFlow_alternating h hc ω⟩ = 0 := by
  let : Fintype m.Dart := Fintype.ofFinite _
  let : Finite m.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Fintype m.Vertex := Fintype.ofFinite _
  let : Fintype (cutRootedMap h hc).Dart := Fintype.ofFinite _
  let : Finite (cutRootedMap h hc).Vertex := inferInstanceAs (Finite (Quotient _))
  let : Fintype (cutRootedMap h hc).Vertex := Fintype.ofFinite _
  have hs (x : m.Vertex → ℚ) : ∑ v, x v * divergence (extendFlow ω.val) v = 0 := by
    rw [sum_origin_mul_divergence (T := m.toRootedMap)]
    calc
      _ = ∑ d ∈ (Finset.univ.filter (fun d => d ∈ cutDartSet m.toRootedMap c)),
          x (m.origin d) * extendFlow ω.val d := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d ∈ cutDartSet m.toRootedMap c <;> simp [hd, extendFlow]
      _ = ∑ d : cutDartSet m.toRootedMap c, x (m.origin d.val) * ω.val d := by
        rw [Finset.sum_subtype (p := fun d => d ∈ cutDartSet m.toRootedMap c) _ (fun d => by simp)]
        exact Fintype.sum_congr _ _ (fun d => congrArg (x (m.origin d.val) * ·) (extendFlow_cut _ d))
      _ = ∑ v, x (cutVertexMap h hc v) * divergence (T := cutRootedMap h hc) ω.val v :=
        (sum_origin_mul_divergence (T := cutRootedMap h hc) ω.val
          (fun v => x (cutVertexMap h hc v))).symm
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hz := congrFun hω v
        change divergence ω.val v = 0 at hz
        rw [hz, mul_zero]
  funext v
  have hv := hs (fun w => if w = v then 1 else 0)
  change divergence (extendFlow ω.val) v = 0
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hv

private theorem cut_face_potential [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes)
    (ω : alternating (cutRootedMap h hc)) (hω : divergenceLinear (cutRootedMap h hc) ω = 0) :
    ∃ φ : (cutRootedMap h hc).Face → ℚ,
      faceCoboundary (cutRootedMap h hc) φ = ω := by
  obtain ⟨ψ, hp⟩ := exists_facePotential_of_isFinitePlanar m.toRootedMap
    (Counting.finitePlanar_of_isPlanar m.planar) (extendFlow ω.val) (extendFlow_alternating h hc ω)
    (extendFlow_divergence h hc ω hω)
  have hψ (d : m.Dart) (hd : d ∈ e.sides) : ψ (m.leftFace d) = ψ m.externalFace := by
    have H := h.connected d hd
    clear hd
    induction H with
    | refl => rfl
    | @tail a b _ hab ih =>
      rcases hab with rfl | ⟨rfl, hs, _, hb⟩
      · simpa only [PeelingD2.leftFace_face] using ih
      · have ha : a ∉ cutDartSet m.toRootedMap c := by
          rintro (ha | ha)
          · exact disjoint_left.mp (h.inside_disjoint_faces hc) hs ha
          · exact hb (List.mem_flatten.mpr ⟨c, hc, ha⟩)
        have hh := hp a
        rw [extendFlow, dite_eq_right ha] at hh
        exact (sub_eq_zero.mp hh.symm).symm.trans ih
  have hψface (d : cutDartSet m.toRootedMap c) :
      ψ (m.leftFace (cutFace h hc d).val) = ψ (m.leftFace d.val) := by
    by_cases hd : m.leftFace d.val ∈ m.inside c
    · rw [cutFace_inner h hc d hd, PeelingD2.leftFace_face]
    · obtain ⟨i, hi⟩ := (cutExteriorEquiv h hc).surjective ⟨d, hd⟩
      have hd' : (cutExteriorEquiv h hc i).val = d := congrArg Subtype.val hi
      rw [← hd', cutFace_exterior, cutExteriorEquiv_val, cutExteriorEquiv_val]
      exact (hψ _ (h.valid.right_side c hc _ (List.getElem_mem
        ((finRotate c.length).symm i).isLt))).trans
          (hψ _ (h.valid.right_side c hc _ (List.getElem_mem i.isLt))).symm
  let φ : (cutRootedMap h hc).Face → ℚ :=
    Quotient.lift (fun d => ψ (m.leftFace d.val)) (fun _ _ hcyc =>
      eq_of_sameCycle (f := fun a : cutDartSet m.toRootedMap c => ψ (m.leftFace a.val))
        hψface (by rw [← cutRootedMap_face h hc]; exact hcyc))
  refine ⟨φ, Subtype.ext (funext fun d => ?_)⟩
  change ψ (m.leftFace d.val) - ψ (m.leftFace (m.edge d.val)) = ω.val d
  rw [← hp, extendFlow_cut]

/-- Every finite cut-out hole has genus zero. The divergence-free flows of the
cut extend by zero to the ambient map, and their ambient face potentials
are constant on the explored faces. -/
theorem cutRootedMap_finitePlanar [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) :
    (cutRootedMap h hc).IsFinitePlanar := by
  let u := cutRootedMap h hc
  refine ⟨inferInstance, ?_⟩
  have hEq : LinearMap.range (faceCoboundary u) = LinearMap.ker (divergenceLinear u) := by
    apply le_antisymm (range_faceCoboundary_le_ker_divergenceLinear u)
    intro ω hω
    exact cut_face_potential h hc ω hω
  have hh := congrArg (fun N : Submodule ℚ (alternating u) => Module.finrank ℚ N) hEq
  rw [finrank_range_faceCoboundary, finrank_ker_divergenceLinear] at hh
  let : Finite u.Face := inferInstanceAs (Finite (Quotient _))
  let : Finite u.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Nonempty u.Face := ⟨u.externalFace⟩
  let : Nonempty u.Vertex := ⟨u.origin u.root⟩
  have hle := Submodule.finrank_le (LinearMap.range (vertexCoboundary u))
  rw [finrank_range_vertexCoboundary, finrank_alternating] at hle
  have hf : 0 < Nat.card u.Face := Nat.card_pos
  have hv : 0 < Nat.card u.Vertex := Nat.card_pos
  change Nat.card u.Vertex + Nat.card u.Face = Nat.card u.Edge + 2
  omega

end GrowthFragmentationMartingales.P63
