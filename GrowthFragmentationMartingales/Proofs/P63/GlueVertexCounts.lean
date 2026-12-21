/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueVertex
public import GrowthFragmentationMartingales.Proofs.P63.OrbitCounts

@[expose] public section

open Set Function BGW.RandomMaps PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles PercolationLooptrees PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]

/-- Darts at vertices which are entirely internal to the explored region. -/
def internalDarts (e : WithHoles m.toRootedMap) : Set m.Dart :=
  {a | ∀ n : ℕ, IsGlued e ((m.vertex ^ n) a)}

theorem internalDarts_vertex (e : WithHoles m.toRootedMap) (d : m.Dart) :
    m.vertex d ∈ internalDarts e ↔ d ∈ internalDarts e := by
  change (∀ n : ℕ, IsGlued e ((m.vertex ^ n) (m.vertex d))) ↔
    (∀ n : ℕ, IsGlued e ((m.vertex ^ n) d))
  constructor
  · intro h n
    have H := h (n + orderOf m.vertex - 1)
    have hpos : 0 < orderOf m.vertex := by
      let : Fintype m.Dart := Fintype.ofFinite _
      exact orderOf_pos _
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega),
      pow_add, pow_orderOf_eq_one, mul_one] at H
    exact H
  · intro h n
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
    exact h _

theorem internal_vertex_iff (d : m.Dart) :
    m.origin d ∈ internalVertexSet e ↔ d ∈ internalDarts e := by
  constructor
  · intro h n
    have he : m.origin ((m.vertex ^ n) d) = m.origin d :=
      Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm
    obtain ⟨h₁, h₂⟩ := h _ he
    refine ⟨h₁, ?_, ?_⟩
    · rintro h
      obtain ⟨c, hc, h⟩ := List.mem_flatten.mp h
      exact (h₂ c hc).1 h
    · rintro h
      obtain ⟨c, hc, h⟩ := List.mem_flatten.mp h
      exact (h₂ c hc).2 h
  · intro h a ha
    obtain ⟨n, rfl⟩ := (show m.vertex.SameCycle d a from (Quotient.exact ha).symm).exists_nat_pow_eq
    exact ⟨(h n).1, fun c hc => ⟨fun hm => (h n).2.1 (List.mem_flatten.mpr ⟨c, hc, hm⟩),
      fun hm => (h n).2.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩)⟩⟩

private theorem internalDarts_meetSet :
    meetSet m.vertex (internalDarts e) = internalVertexSet e := by
  ext v
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (internal_vertex_iff d).mpr hd
  · intro hv
    have he : m.origin v.out = v := Quotient.out_eq v
    exact ⟨v.out, (internal_vertex_iff _).mp (he.symm ▸ hv), he⟩

namespace GlueData

variable (U : GlueData e) (h : Frontier e) [∀ i, Finite (U.filling i).Dart]

omit [∀ i, Finite (U.filling i).Dart] in
private theorem embed_not_mem_fillingDarts_iff {d : m.Dart} (hd : d ∈ e.sides) :
    U.embed h d ∉ U.fillingDarts h ↔ IsGlued e d := by
  refine ⟨fun hn => ?_, U.embed_fillingDarts_of_glued h⟩
  obtain ⟨a, ha⟩ := (U.not_mem_fillingDarts_iff h _).mp hn
  rw [U.dartEquiv_glued, U.embed_of_mem h hd] at ha
  have he := congrArg Subtype.val (Sum.inl.inj ha)
  change a.val = d at he
  rw [← he]
  exact a.property

omit [∀ i, Finite (U.filling i).Dart] in
private theorem vertex_pow_embed {d : m.Dart} (hd : d ∈ internalDarts e) (n : ℕ) :
    (U.vertex h ^ n) (U.embed h d) = U.embed h ((m.vertex ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' m.vertex, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      U.vertex_embed_glued h (hd n)]

omit [∀ i, Finite (U.filling i).Dart] in
theorem embed_avoidSet (d : internalDarts e) :
    U.embed h d.val ∈ avoidSet (U.vertex h) (U.fillingDarts h) := by
  intro n
  rw [U.vertex_pow_embed h d.property]
  exact U.embed_fillingDarts_of_glued h (d.property n)

omit [∀ i, Finite (U.filling i).Dart] in
theorem internalDarts_of_embed_avoid {d : m.Dart} (hd : d ∈ e.sides)
    (ha : U.embed h d ∈ avoidSet (U.vertex h) (U.fillingDarts h)) :
    d ∈ internalDarts e := by
  have H (n : ℕ) : (U.vertex h ^ n) (U.embed h d) = U.embed h ((m.vertex ^ n) d) ∧
      IsGlued e ((m.vertex ^ n) d) := by
    induction n with
    | zero =>
      have h₀ : U.embed h d ∉ U.fillingDarts h := by simpa using ha 0
      exact ⟨rfl, (U.embed_not_mem_fillingDarts_iff h hd).mp h₀⟩
    | succ n ih =>
      have hh : (U.vertex h ^ (n + 1)) (U.embed h d) =
          U.embed h ((m.vertex ^ (n + 1)) d) := by
        rw [pow_succ', pow_succ' m.vertex, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1,
          U.vertex_embed_glued h ih.2]
      have hside : (m.vertex ^ (n + 1)) d ∈ e.sides := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        change m.leftFace (m.vertex ((m.vertex ^ n) d)) ∈ e.faces
        rw [K5Potential.leftFace_vertex]
        exact ((isGlued_edge h _).mpr ih.2).1
      refine ⟨hh, (U.embed_not_mem_fillingDarts_iff h hside).mp ?_⟩
      rw [← hh]
      exact ha (n + 1)
  exact fun n => (H n).2

/-- A dart whose glued vertex orbit misses all fillings corresponds to a dart
at an internal vertex of the explored region. -/
noncomputable def avoidEquiv :
    internalDarts e ≃ avoidSet (U.vertex h) (U.fillingDarts h) := by
  let F (d : internalDarts e) : avoidSet (U.vertex h) (U.fillingDarts h) :=
    ⟨U.embed h d.val, U.embed_avoidSet h d⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b hab
    have hea : IsGlued e a.val := by simpa using a.property 0
    have heb : IsGlued e b.val := by simpa using b.property 0
    have he : U.embed h a.val = U.embed h b.val := congrArg Subtype.val hab
    rw [U.embed_of_mem h hea.1, U.embed_of_mem h heb.1] at he
    have H := congrArg (fun x : e.sides => x.val) (Sum.inl.inj he)
    exact Subtype.ext H
  · intro b
    have hb : b.val ∉ U.fillingDarts h := by simpa using b.property 0
    obtain ⟨a, ha⟩ := (U.not_mem_fillingDarts_iff h _).mp hb
    have ha' : U.embed h a.val = b.val := by
      rw [U.embed_of_mem h a.property.1, ← U.dartEquiv_glued h a]
      exact ha
    have hi' : U.embed h a.val ∈ avoidSet (U.vertex h) (U.fillingDarts h) := by
      rw [ha']
      exact b.property
    have hi := U.internalDarts_of_embed_avoid h a.property.1 hi' 
    exact ⟨⟨a.val, hi⟩, Subtype.ext ha'⟩

omit [∀ i, Finite (U.filling i).Dart] in
theorem avoidEquiv_val (a : internalDarts e) :
    (U.avoidEquiv h a).val = U.embed h a.val := rfl

private theorem internalOrbit_count :
    (meetSet (U.vertex h) (U.fillingDarts h))ᶜ.ncard = internalVertices e := by
  rw [compl_meetSet, ← card_orbitClass_frPerm, internalVertices, ← internalDarts_meetSet]
  change _ = (meetSet m.vertex (internalDarts e)).ncard
  rw [← card_orbitClass_frPerm]
  symm
  apply card_orbitClass_congr (U.avoidEquiv h)
  intro d
  apply Subtype.ext
  rw [U.avoidEquiv_val, frPerm_apply, frPerm_apply,
    firstReturn_eq_iterate (k := 1) one_pos
      (by simpa only [iterate_one] using (internalDarts_vertex e d.val).mpr d.property)
      (fun _ h₁ h₂ => by omega)]
  have he : U.vertex h (U.embed h d.val) = U.embed h (m.vertex d.val) :=
    U.vertex_embed_glued h (by simpa using d.property 0)
  rw [firstReturn_eq_iterate (k := 1) one_pos ?_ (fun _ h₁ h₂ => by omega)]
  · simpa only [iterate_one, U.avoidEquiv_val] using he.symm
  · rw [iterate_one, U.avoidEquiv_val, he]
    exact U.embed_avoidSet h ⟨m.vertex d.val, (internalDarts_vertex e d.val).mpr d.property⟩

noncomputable def fillingDartEquiv :
    (Σ i, (U.filling i).Dart) ≃ U.fillingDarts h :=
  Equiv.ofBijective (fun a => ⟨U.dartEquiv h (.inr a), ⟨a, rfl⟩⟩)
    ⟨fun _ _ H => Sum.inr.inj ((U.dartEquiv h).injective (congrArg Subtype.val H)),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- The noninternal vertices of the glued rotation are indexed by the
vertices of the separate fillings. -/
noncomputable def fillingOrbitEquiv
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    (Σ i, OrbitClass (U.filling i).vertex) ≃ meetSet (U.vertex h) (U.fillingDarts h) :=
  (orbitSigmaEquiv (fun i => (U.filling i).vertex)).symm.trans
    ((Counting.MapIso.cycles (a := Equiv.sigmaCongrRight (fun i => (U.filling i).vertex))
        (b := frPerm (U.vertex h) (U.fillingDarts h)) (U.fillingDartEquiv h) (by
          rintro ⟨i, d⟩
          apply Subtype.ext
          exact (U.firstReturn_glued_vertex h hl i d).symm)).trans
      (orbitMeetEquiv (U.vertex h) (U.fillingDarts h)))

theorem fillingOrbitEquiv_origin
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c)
    (i : Fin e.holes.length) (d : (U.filling i).Dart) :
    (U.fillingOrbitEquiv h hl ⟨i, orb (U.filling i).vertex d⟩).val =
      (U.gluedMap h).origin (U.fillingEmbed h i d) := by
  let p := Equiv.sigmaCongrRight (fun j => (U.filling j).vertex)
  have he : orbitSigmaEquiv (fun j => (U.filling j).vertex) (orb p ⟨i, d⟩) =
      ⟨i, orb (U.filling i).vertex d⟩ := rfl
  change _ = orb (U.vertex h) (U.fillingEmbed h i d)
  calc
    _ = (U.fillingOrbitEquiv h hl
          (orbitSigmaEquiv (fun j => (U.filling j).vertex) (orb p ⟨i, d⟩))).val :=
      congrArg (fun a : Σ j, OrbitClass (U.filling j).vertex => (U.fillingOrbitEquiv h hl a).val) he.symm
    _ = _ := by
      unfold fillingOrbitEquiv
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl

private theorem fillingOrbit_count
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    (meetSet (U.vertex h) (U.fillingDarts h)).ncard = ∑ i, Nat.card (U.filling i).Vertex := by
  change _ = ∑ i, Nat.card (OrbitClass (U.filling i).vertex)
  rw [← Nat.card_coe_set_eq, ← Nat.card_sigma]
  exact Nat.card_congr (U.fillingOrbitEquiv h hl).symm

/-- A glued map has one vertex per filling vertex and one per internal
vertex of the explored region. -/
theorem glued_vertex_count (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c) :
    Nat.card (U.gluedMap h).Vertex = internalVertices e + ∑ i, Nat.card (U.filling i).Vertex := by
  have H := ncard_compl_add_ncard (meetSet (U.vertex h) (U.fillingDarts h))
  rw [U.internalOrbit_count h, U.fillingOrbit_count h hl] at H
  exact H.symm

end GlueData

end GrowthFragmentationMartingales.P63
