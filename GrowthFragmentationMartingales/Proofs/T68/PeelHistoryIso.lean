/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrientedHistoryMass

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

private theorem frontier_right {m : BMap} {e : WithHoles m.toRootedMap} (h : Valid e)
    {d : m.Dart} (hd : d ∈ e.holes.flatten) : m.edge d ∈ e.sides := by
  obtain ⟨cy, hc, hm⟩ := List.mem_flatten.mp hd
  exact h.right_side cy hc d hm

private theorem across_inj {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s) (hv : Valid e) :
    Set.InjOn (across f) {d | d ∈ e.holes.flatten} := by
  intro a ha b hb he
  exact m.edge.injective (hf.bijOn.injOn (frontier_right hv ha) (frontier_right hv hb)
    (u.edge.injective he))

private theorem idxOf_map_on {D E : Type*} (g : D → E) (d : D) (l : List D)
    (hinj : ∀ a ∈ l, g a = g d → a = d) : (l.map g).idxOf (g d) = l.idxOf d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = d
    · subst a
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun he => h (hinj a (by simp) he)),
        List.idxOf_cons_ne _ h, ih (fun b hb => hinj b (List.mem_cons_of_mem _ hb))]

theorem after_map_on {m u : BMap} (g : m.Dart → u.Dart)
    {d : m.Dart} {cy : List m.Dart} (hinj : ∀ a ∈ cy, g a = g d → a = d) :
    after (g d) (cy.map g) = (after d cy).map g := by
  simp only [after, idxOf_map_on _ _ _ hinj, ← List.map_rotate, ← List.map_tail]

private theorem imageState_eq_of_iso {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s) :
    imageState f e = s := by
  apply state_ext hf.holes.symm
  ext F
  change (∃ d ∈ e.sides, u.leftFace (f d) = F) ↔ F ∈ s.faces
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact hf.bijOn.mapsTo hd
  · intro hF
    have hh : u.leftFace F.out = F := Quotient.out_eq F
    have H : F.out ∈ s.sides := by rwa [show F.out ∈ s.sides ↔ u.leftFace F.out ∈ s.faces from Iff.rfl, hh]
    obtain ⟨d, hd, he⟩ := hf.bijOn.surjOn H
    exact ⟨d, hd, he ▸ hh⟩

private theorem sides_gluing_eq {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    (hd : d ∈ e.sides) : (edgePeel e d).sides = e.sides := by
  ext a
  change m.leftFace a ∈ insert (m.leftFace d) e.faces ↔ a ∈ e.sides
  have hm : m.leftFace d ∈ e.faces := hd
  rw [Set.insert_eq_of_mem hm]
  rfl

private theorem after_gluing_split {m : BMap} {d : m.Dart} {cy : List m.Dart}
    (hop : m.edge d ∈ after d cy) :
    after d cy = gluingFront d cy ++ m.edge d :: gluingBack d cy :=
  split_arc_at hop

private theorem opposite_in_after {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (he : Frontier e) {d : m.Dart} {cy : List m.Dart}
    (hc : cy ∈ e.holes) (hd : d ∈ cy) (hg : d ∈ e.sides) :
    m.edge d ∈ after d cy := by
  have H : m.edge d ∈ d :: after d cy := by
    rw [cons_after hd, List.mem_rotate]
    exact he.opposite_mem hc hd hg
  exact (List.mem_cons.mp H).resolve_left (m.edge_ne d)

/-- Gluing removes exactly the selected dart and its opposite from the
frontier. The order of the surviving darts is given by the two arc lists. -/
theorem mem_frontier_after_gluing {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {d a : m.Dart} (he : Frontier e)
    {cy : List m.Dart} (hc : cy ∈ e.holes) (hd : d ∈ cy) (hg : d ∈ e.sides)
    (ha : a ≠ d) (ha' : a ≠ m.edge d) (hm : a ∈ e.holes.flatten) :
    a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  rw [holes_peel_at he hr hd, List.flatten_append, List.flatten_append]
  rw [hr, List.flatten_append, List.flatten_cons] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ (List.mem_append_left _ hm)
  · rcases List.mem_append.mp hm with hm | hm
    · have hmem : a ∈ d :: after d cy := by rwa [cons_after hd, List.mem_rotate]
      have h := (List.mem_cons.mp hmem).resolve_left ha
      rw [after_gluing_split (opposite_in_after he hc hd hg)] at h
      have hf : m.leftFace d ∈ e.faces := hg
      rw [peelHole_eq_gluingDaughters hf]
      have H : a ∈ ([gluingFront d cy, gluingBack d cy].filter (· ≠ [])).flatten := by
        rcases List.mem_append.mp h with h | h
        · exact List.mem_flatten.mpr ⟨_, List.mem_filter.mpr ⟨by simp,
            decide_eq_true (List.ne_nil_of_mem h)⟩, h⟩
        · have hb := (List.mem_cons.mp h).resolve_left ha'
          exact List.mem_flatten.mpr ⟨_, List.mem_filter.mpr ⟨by simp,
            decide_eq_true (List.ne_nil_of_mem hb)⟩, hb⟩
      exact List.mem_append_left _ (List.mem_append_right _ H)
    · exact List.mem_append_right _ hm

theorem glued_after_gluing {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {d a : m.Dart} (he : Frontier e)
    {cy : List m.Dart} (hc : cy ∈ e.holes) (hd : d ∈ cy) (hg : d ∈ e.sides)
    (h : IsGlued (edgePeel e d) a) : IsGlued e a ∨ a = d ∨ a = m.edge d := by
  by_cases ha : a = d ∨ a = m.edge d
  · exact Or.inr ha
  · left
    have hs : a ∈ e.sides := sides_gluing_eq hg ▸ h.1
    apply (isGlued_iff he hs).mpr
    intro hm
    refine h.2.2 (mem_frontier_after_gluing he hc hd hg ?_ ?_ hm)
    · exact fun H => ha (Or.inr (by rw [← H, m.edge_edge]))
    · exact fun H => ha (Or.inl (m.edge.injective H))

/-- The length of the initial arc fixes the matching dart in the ordered
frontier. Thus an isomorphism of the old histories survives the same gluing
in two completions. -/
theorem gluing_isIso_of_front_length {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart}
    (he : Frontier e) (hf : IsIso f e s)
    {c : List m.Dart} {d : m.Dart} (hc : c ∈ e.holes) (hd : d ∈ c)
    (hg : d ∈ e.sides)
    (hlen : (gluingFront d c).length =
      (gluingFront (across f d) (c.map (across f))).length)
    (hop' : u.edge (across f d) ∈ after (across f d) (c.map (across f))) :
    IsIso f (edgePeel e d) (edgePeel s (across f d)) := by
  let g := across f
  have hop := opposite_in_after he hc hd hg
  have ha := after_map_on g (d := d) (cy := c) (fun a ha h =>
    across_inj hf he.valid (List.mem_flatten.mpr ⟨c, hc, ha⟩)
      (List.mem_flatten.mpr ⟨c, hc, hd⟩) h)
  have heq : g (m.edge d) = u.edge (g d) := by
    rw [after_gluing_split hop', after_gluing_split hop, List.map_append, List.map_cons] at ha
    have H := congrArg (fun l : List u.Dart => l[(gluingFront (g d) (c.map g)).length]?) ha
    have hh : ((gluingFront d c).map g).length = (gluingFront (g d) (c.map g)).length := by
      simpa only [List.length_map] using hlen
    have H₁ : (gluingFront (g d) (c.map g) ++ u.edge (g d) :: gluingBack (g d) (c.map g))[(gluingFront (g d) (c.map g)).length]? = some (u.edge (g d)) := by simp
    have H₂ : ((gluingFront d c).map g ++ g (m.edge d) :: (gluingBack d c).map g)[(gluingFront (g d) (c.map g)).length]? = some (g (m.edge d)) := by rw [← hh]; simp
    exact (Option.some.inj (H₁.symm.trans (H.trans H₂))).symm

  have hpair : f d = g d := by
    change u.edge (f (m.edge (m.edge d))) = u.edge (g d) at heq
    rw [m.edge_edge] at heq
    exact u.edge.injective heq
  have hf₀ := sideEmbedding_of_isIso hf
  have hsub : (edgePeel e d).faces ⊆ e.faces := by
    intro F hF
    exact (Set.mem_insert_iff.mp hF).elim (fun h => h.symm ▸ hg) id
  have hF : SideEmbedding (edgePeel e d) f := by
    refine ⟨?_, hf.root, fun a ha => hf.face a (sides_gluing_eq hg ▸ ha), ?_⟩
    · rw [sides_gluing_eq hg]
      exact hf.bijOn.injOn
    · intro a ha
      rcases glued_after_gluing he hc hd hg ha with ha | rfl | rfl
      · exact hf₀.edge a ha
      · exact u.edge.injective (by simpa only [g, across, u.edge_edge] using hpair.symm)
      · rw [m.edge_edge, hpair, ← across]
  have hfront := he.peel ⟨c, hc, hd⟩
  have H := hF.image_iso (by rfl) le_rfl hfront
  rw [hF.image_peel he ⟨c, hc, hd⟩ (by rfl) (he.peeled_glued ⟨c, hc, hd⟩),
    imageState_eq_of_iso hf] at H
  exact H

private theorem leftFace_pow {m : BMap} (d : m.Dart) (i : ℕ) :
    m.leftFace ((m.face ^ i) d) = m.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

private noncomputable def discoveryExtension {m u : BMap} (f : m.Dart → u.Dart)
    (d : m.Dart) (b : u.Dart) (a : m.Dart) : u.Dart :=
  if ha : m.leftFace a = m.leftFace d then (u.face ^ (exists_face_pow ha).choose) b else f a

private theorem discoveryExtension_pow {m u : BMap} {f : m.Dart → u.Dart}
    {d : m.Dart} {b : u.Dart}
    (hper : Function.minimalPeriod m.face d = Function.minimalPeriod u.face b) (i : ℕ) :
    discoveryExtension f d b ((m.face ^ i) d) = (u.face ^ i) b := by
  let ha := leftFace_pow d i
  rw [discoveryExtension, dite_eq_left ha]
  obtain ⟨hl, he⟩ := (exists_face_pow ha).choose_spec
  have hp : 0 < Function.minimalPeriod m.face d := Nat.zero_le _ |>.trans_lt hl
  have hidx : (exists_face_pow ha).choose = i % Function.minimalPeriod m.face d := by
    apply Function.iterate_injOn_Iio_minimalPeriod hl (Nat.mod_lt _ hp)
    change m.face^[ (exists_face_pow ha).choose ] d = m.face^[ i % Function.minimalPeriod m.face d ] d
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, he]
    exact (Function.iterate_mod_minimalPeriod_eq (f := m.face) (x := d) (n := i)).symm
  rw [hidx, hper, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]

private theorem fresh_edge_mem {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    {d a : m.Dart} {cy : List m.Dart} (he : Frontier e)
    (hc : cy ∈ e.holes) (hd : d ∈ cy) (hf : m.leftFace d ∉ e.faces)
    (ha : m.leftFace a = m.leftFace d) (hne : a ≠ d) :
    m.edge a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨i, hi, heq⟩ := exists_face_pow ha
  have hi₀ : i ≠ 0 := by
    intro hz
    subst i
    exact hne (by simpa using heq.symm)
  obtain ⟨l, r, hcr⟩ := List.append_of_mem hc
  rw [holes_peel_at he hcr hd, List.flatten_append, List.flatten_append]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [peelHole, ite_eq_right hf]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  apply List.mem_append_left
  have hn : Function.minimalPeriod m.face d - 1 - i < Function.minimalPeriod m.face d - 1 := by omega
  apply List.mem_map.mpr
  refine ⟨_, List.mem_range.mpr hn, ?_⟩
  rw [show Function.minimalPeriod m.face d - 1 - (Function.minimalPeriod m.face d - 1 - i) = i by omega,
    heq]

private theorem old_frontier_mem_after_discovery {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {d a : m.Dart} (he : Frontier e)
    {cy : List m.Dart} (hc : cy ∈ e.holes) (hd : d ∈ cy)
    (hf : m.leftFace d ∉ e.faces) (hm : a ∈ e.holes.flatten) (ha : a ≠ d) :
    a ∈ (edgePeel e d).holes.flatten := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem hc
  rw [holes_peel_at he hr hd, List.flatten_append, List.flatten_append]
  rw [hr, List.flatten_append, List.flatten_cons] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ (List.mem_append_left _ hm)
  · rcases List.mem_append.mp hm with hm | hm
    · have hmem : a ∈ d :: after d cy := by rwa [cons_after hd, List.mem_rotate]
      have h := (List.mem_cons.mp hmem).resolve_left ha
      rw [peelHole, ite_eq_right hf]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h))
    · exact List.mem_append_right _ hm

private theorem glued_after_discovery {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {d a : m.Dart} (he : Frontier e)
    {cy : List m.Dart} (hc : cy ∈ e.holes) (hd : d ∈ cy)
    (hf : m.leftFace d ∉ e.faces) (h : IsGlued (edgePeel e d) a) :
    IsGlued e a ∨ a = d ∨ a = m.edge d := by
  rcases Set.mem_insert_iff.mp h.1 with hnew | hold
  · right
    left
    by_contra hn
    exact h.2.2 (fresh_edge_mem he hc hd hf hnew hn)
  · by_cases ha : a = m.edge d
    · exact Or.inr (Or.inr ha)
    · left
      apply (isGlued_iff he hold).mpr
      intro hm
      exact h.2.2 (old_frontier_mem_after_discovery he hc hd hf hm
        (fun H => ha (by rw [← H, m.edge_edge])))

/-- Discovering a face of the same degree in two matching histories extends
the matching isomorphism by matching the fresh cyclic rotations. -/
theorem discovery_same_of_period {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart}
    (he : Frontier e) (hf : IsIso f e s) {d : m.Dart} {cy : List m.Dart}
    (hc : cy ∈ e.holes) (hd : d ∈ cy)
    (hm : m.leftFace d ∉ e.faces) (hu : u.leftFace (across f d) ∉ s.faces)
    (hper : Function.minimalPeriod m.face d = Function.minimalPeriod u.face (across f d)) :
    (edgePeel e d).Same (edgePeel s (across f d)) := by
  let b := across f d
  let F := discoveryExtension f d b
  have hold {a : m.Dart} (ha : a ∈ e.sides) : F a = f a := by
    rw [show F a = discoveryExtension f d b a from rfl, discoveryExtension,
      dite_eq_right (fun (h : m.leftFace a = m.leftFace d) => hm (h ▸ ha))]
  have hpow (i : ℕ) : F ((m.face ^ i) d) = (u.face ^ i) b :=
    discoveryExtension_pow hper i
  have hFd : F d = b := by simpa using hpow 0
  have hroot := hf.root
  have hde : m.edge d ∈ e.sides := he.valid.right_side cy hc d hd
  have hEmb : SideEmbedding (edgePeel e d) F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha x hx hax
      rcases Set.mem_insert_iff.mp ha with ha | ha <;>
        rcases Set.mem_insert_iff.mp hx with hx | hx
      · obtain ⟨i, hi, hia⟩ := exists_face_pow ha
        obtain ⟨j, hj, hjx⟩ := exists_face_pow hx
        rw [← hia, ← hjx, hpow, hpow] at hax
        have hi' : i < Function.minimalPeriod u.face b := hper ▸ hi
        have hj' : j < Function.minimalPeriod u.face b := hper ▸ hj
        have hij := Function.iterate_injOn_Iio_minimalPeriod hi' hj'
          (by simpa only [Equiv.Perm.coe_pow] using hax)
        exact hia.symm.trans (hij ▸ hjx)
      · obtain ⟨i, hi, hia⟩ := exists_face_pow ha
        rw [← hia, hpow, hold hx] at hax
        exact False.elim (hu (by rw [← leftFace_pow b i, hax]; exact hf.bijOn.mapsTo hx))
      · obtain ⟨i, hi, hix⟩ := exists_face_pow hx
        rw [← hix, hpow, hold ha] at hax
        exact False.elim (hu (by rw [← leftFace_pow b i, ← hax]; exact hf.bijOn.mapsTo ha))
      · exact hf.bijOn.injOn ha hx (by rwa [hold ha, hold hx] at hax)
    · exact (hold he.valid.external).trans hroot
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with ha | ha
      · obtain ⟨i, _, rfl⟩ := exists_face_pow ha
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hpow, hpow, pow_succ', Equiv.Perm.mul_apply]
      · rw [hold ha, hold (face_mem_sides.mpr ha), hf.face a ha]
    · intro a ha
      rcases glued_after_discovery he hc hd hm ha with ha | rfl | rfl
      · have hb := (isGlued_edge he a).mpr ha
        rw [hold ha.1, hold hb.1, (sideEmbedding_of_isIso hf).edge a ha]
      · rw [hold hde, hFd]
        simp only [b, across, u.edge_edge]
      · rw [m.edge_edge, hFd, hold hde]
        rfl
  have hfront := he.peel ⟨cy, hc, hd⟩
  have hS := hEmb.image_iso (by rfl) le_rfl hfront
  have him : imageState F e = s := by
    have H := imageState_eq_of_iso hf
    rw [← H]
    apply state_ext
    · apply List.map_congr_left
      intro c hc
      apply List.map_congr_left
      intro a ha
      change u.edge (F (m.edge a)) = u.edge (f (m.edge a))
      rw [hold (he.valid.right_side c hc a ha)]
    · ext g
      change (∃ a ∈ e.sides, u.leftFace (F a) = g) ↔ (∃ a ∈ e.sides, u.leftFace (f a) = g)
      exact exists_congr fun a => and_congr_right fun ha => by rw [hold ha]
  rw [hEmb.image_peel he ⟨cy, hc, hd⟩ (by rfl) (he.peeled_glued ⟨cy, hc, hd⟩), him] at hS
  have hd' : across F d = b := by
    change u.edge (F (m.edge d)) = _
    rw [hold hde]
    rfl
  rw [hd'] at hS
  exact ⟨F, hS⟩

/-- Two external-only states of the same perimeter are isomorphic, regardless
of the completions they sit in. -/
theorem start_same_of_perimeter {m u : BMap} [Finite m.Dart]
    (hp : m.perimeter = u.perimeter) :
    (WithHoles.start m.toRootedMap).Same (WithHoles.start u.toRootedMap) := by
  let d := m.edge m.root
  let b := u.edge u.root
  let e := WithHoles.start m.toRootedMap
  let F := discoveryExtension (fun _ => b) d b
  have hper : Function.minimalPeriod m.face d = Function.minimalPeriod u.face b := by
    rw [← faceDeg_eq_period m d, ← faceDeg_eq_period u b]
    exact hp
  have hpow (i : ℕ) : F ((m.face ^ i) d) = (u.face ^ i) b :=
    discoveryExtension_pow hper i
  have hEmbed : SideEmbedding e F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha x hx hax
      obtain ⟨i, hi, hia⟩ := exists_face_pow (m := m) (d := d) (Set.mem_singleton_iff.mp ha)
      obtain ⟨j, hj, hjx⟩ := exists_face_pow (m := m) (d := d) (Set.mem_singleton_iff.mp hx)
      rw [← hia, ← hjx, hpow, hpow] at hax
      have hi' : i < Function.minimalPeriod u.face b := hper ▸ hi
      have hj' : j < Function.minimalPeriod u.face b := hper ▸ hj
      have hij := Function.iterate_injOn_Iio_minimalPeriod hi' hj'
        (by simpa only [Equiv.Perm.coe_pow] using hax)
      exact hia.symm.trans (hij ▸ hjx)
    · simpa only [pow_zero, Equiv.Perm.one_apply] using hpow 0
    · intro a ha
      obtain ⟨i, _, rfl⟩ := exists_face_pow (m := m) (d := d) (Set.mem_singleton_iff.mp ha)
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hpow, hpow, pow_succ', Equiv.Perm.mul_apply]
    · intro a ha
      have hm : m.edge a ∈ m.boundary :=
        (boundary_mem (perimeter_pos m) _).mpr (by simpa only [m.edge_edge] using Set.mem_singleton_iff.mp ha.1)
      exact False.elim (ha.2.2 (List.mem_flatten.mpr ⟨m.boundary, by simp [e, WithHoles.start], hm⟩))
  have hs := hEmbed.image_iso (by rfl) le_rfl (frontier_start m (perimeter_pos m))
  exact ⟨F, (hEmbed.image_start (Set.mem_singleton _)) ▸ hs⟩

private theorem eq_of_same_frontier_dart {m : BMap} {e : WithHoles m.toRootedMap}
    (h : Frontier e) {c k : List m.Dart} (hc : c ∈ e.holes) (hk : k ∈ e.holes)
    {d : m.Dart} (hd : d ∈ c) (hd' : d ∈ k) : c = k := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hk
  have H := List.pairwise_iff_getElem.mp h.holes_disjoint
  rcases lt_trichotomy i.val j.val with hl | he | hr
  · exact False.elim (H i j i.isLt j.isLt hl
      (by simpa only [← List.get_eq_getElem, hi] using hd)
      (by simpa only [← List.get_eq_getElem, hj] using hd'))
  · rw [← hi, ← hj, Fin.ext he]
  · exact False.elim (H j i j.isLt i.isLt hr
      (by simpa only [← List.get_eq_getElem, hj] using hd')
      (by simpa only [← List.get_eq_getElem, hi] using hd))

private theorem realizedLetter_geometry {m : BMap} {A : EdgePeelingAlgorithm} {n p p' : ℕ}
    {s : OrientedStep} (hs : RealizedLetter (m := m) A n p p' s) :
    ∃ d cy, A.next m (A.explore m n) = some d ∧ cy ∈ (A.explore m n).holes ∧ d ∈ cy ∧
      match s with
      | .discovery k => m.leftFace d ∉ (A.explore m n).faces ∧ m.faceDeg (m.leftFace d) = 2 * (k + 1)
      | .gluing j front => m.leftFace d ∈ (A.explore m n).faces ∧ m.edge d ∈ after d cy ∧
          (gluingFront d cy).length = 2 * (if front then p' else j) := by
  cases hs with
  | discovery hd hc hm hf _ hface =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hf, hface⟩
  | front hd hc hm hf hop ha _ =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hf, hop, ha⟩
  | back hd hc hm hf hop ha _ =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hf, hop, ha⟩

/-- A common realized letter and half-perimeter data determine the next
history up to isomorphism. -/
theorem same_succ_of_realizedLetter {m u : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) {n p p' : ℕ} {s : OrientedStep}
    (h : (A.explore m n).Same (A.explore u n))
    (hm : RealizedLetter (m := m) A n p p' s) (hu : RealizedLetter (m := u) A n p p' s) :
    (A.explore m (n + 1)).Same (A.explore u (n + 1)) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨d, cy, hd, hc, hdc, hm⟩ := realizedLetter_geometry hm
  obtain ⟨b, cz, hb, hz, hbz, hu⟩ := realizedLetter_geometry hu
  have he := explore_reachable A m n
  have hs := explore_reachable A u n
  have hfront := frontier_of_reachable (perimeter_pos m) he
  have hfront' := frontier_of_same hf hfront (valid_of_edgeReachable (perimeter_pos u) hs)
    (frontier_chain_of_reachable he)
  have H := A.next_eq m u _ _ f he hs hf
  rw [hd, hb, Option.map_some, Option.some.injEq] at H
  subst b
  have hz' : cy.map (across f) ∈ (A.explore u n).holes := by
    rw [hf.holes]
    exact List.mem_map_of_mem hc
  have hz_eq : cz = cy.map (across f) :=
    eq_of_same_frontier_dart hfront' hz hz' hbz (List.mem_map_of_mem hdc)
  subst cz
  rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore, hd, hb]
  cases s with
  | discovery k =>
    exact discovery_same_of_period hfront hf hc hdc hm.1 hu.1
      ((faceDeg_eq_period m d).symm.trans ((hm.2.trans hu.2.symm).trans (faceDeg_eq_period u _)))
  | gluing j front =>
    exact ⟨f, gluing_isIso_of_front_length hfront hf hc hdc hm.1
      (hm.2.2.trans hu.2.2.symm) hu.2.1⟩

/-- Any two finite realizations of one ordered word and starting perimeter
give the same final exploration history. The claim includes realizations
under different completions of the side holes. -/
theorem same_history_of_realized_word {m u : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (hp : m.perimeter = u.perimeter)
    (n : ℕ) (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hm : ∀ i < n, RealizedLetter (m := m) A i (P i) (P (i + 1)) (word i))
    (hu : ∀ i < n, RealizedLetter (m := u) A i (P i) (P (i + 1)) (word i)) :
    (A.explore m n).Same (A.explore u n) := by
  induction n with
  | zero => exact start_same_of_perimeter hp
  | succ n ih =>
    exact same_succ_of_realizedLetter A
      (ih (fun i hi => hm i (Nat.lt_succ_of_lt hi)) (fun i hi => hu i (Nat.lt_succ_of_lt hi)))
      (hm n (Nat.lt_succ_self _)) (hu n (Nat.lt_succ_self _))

theorem chop_map_on {D E : Type*} (g : D → E) (d : D) (l : List D)
    (hinj : ∀ a ∈ l, g a = g d → a = d) :
    (l.map g).takeWhile (fun x => decide (x ≠ g d)) =
      (l.takeWhile (fun x => decide (x ≠ d))).map g ∧
    (l.map g).dropWhile (fun x => decide (x ≠ g d)) =
      (l.dropWhile (fun x => decide (x ≠ d))).map g := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    by_cases h : a = d
    · subst a
      simp
    · have h' : g a ≠ g d := fun he => h (hinj a (by simp) he)
      have H := ih fun b hb => hinj b (List.mem_cons_of_mem _ hb)
      have ha : (fun x => decide (x ≠ d)) a = true := decide_eq_true h
      have ha' : (fun x => decide (x ≠ g d)) (g a) = true := decide_eq_true h'
      simp only [List.map_cons, List.takeWhile_cons, List.dropWhile_cons, ha, ha',
        ite_true, H.1, H.2, and_self]

/-- Every realized letter transports through a matching exploration at the
next step. In particular a finite representative can be used to read the
ordered outcome in a different finite completion. -/
theorem RealizedLetter.transport {m u : BMap} [Finite m.Dart]
    {A : EdgePeelingAlgorithm} {i p p' : ℕ} {s : OrientedStep} {f : m.Dart → u.Dart}
    (h : RealizedLetter (m := m) A i p p' s)
    (hf : IsIso f (A.explore m (i + 1)) (A.explore u (i + 1))) :
    RealizedLetter (m := u) A i p p' s := by
  have hf₀ := finite_history_prefix_iso A (Nat.le_succ i) hf
  let e := A.explore m i
  let t := A.explore u i
  let g := across f
  have H (d : m.Dart) (cy : List m.Dart) (hd : A.next m e = some d) (hc : cy ∈ e.holes)
      (hm : d ∈ cy) :
      A.next u t = some (g d) ∧ cy.map g ∈ t.holes ∧ g d ∈ cy.map g ∧
      (m.leftFace d ∈ e.faces ↔ u.leftFace (g d) ∈ t.faces) ∧
      Function.minimalPeriod m.face d = Function.minimalPeriod u.face (g d) ∧
      (m.edge d ∈ after d cy → u.edge (g d) ∈ after (g d) (cy.map g)) ∧
      (d ∈ e.sides → (gluingFront (g d) (cy.map g)).length = (gluingFront d cy).length ∧
        (gluingBack (g d) (cy.map g)).length = (gluingBack d cy).length) := by
    have Hnext := A.next_eq m u e t f (explore_reachable A m i) (explore_reachable A u i) hf₀
    rw [hd, Option.map_some] at Hnext
    have hu : cy.map g ∈ t.holes := by rw [hf₀.holes]; exact List.mem_map_of_mem hc
    have hfront := frontier_of_reachable (perimeter_pos m) (explore_reachable A m i)
    have hnext : A.explore m (i + 1) = edgePeel e d := by rw [EdgePeelingAlgorithm.explore, hd]
    have hnext' : A.explore u (i + 1) = edgePeel t (g d) := by
      rw [EdgePeelingAlgorithm.explore, Hnext]
    have hgl := hfront.peeled_glued ⟨cy, hc, hm⟩
    rw [← hnext] at hgl
    have he := (sideEmbedding_of_isIso hf).edge _ hgl
    have hFd : f d = g d := by simpa only [m.edge_edge, g, across] using he
    have hEuler : m.leftFace d ∈ e.faces ↔ u.leftFace (g d) ∈ t.faces := by
      rw [← hFd]
      constructor
      · exact fun h => hf₀.bijOn.mapsTo h
      · intro hh
        obtain ⟨a, ha, ha'⟩ := hf₀.bijOn.surjOn hh
        have had : a ∈ (A.explore m (i + 1)).sides := by rw [hnext]; exact Or.inr ha
        have hdd : d ∈ (A.explore m (i + 1)).sides := by rw [hnext]; exact Or.inl rfl
        exact (hf.bijOn.injOn had hdd ha') ▸ ha
    have hper := (sideEmbedding_of_isIso hf).period
      (show d ∈ (A.explore m (i + 1)).sides by rw [hnext]; exact Or.inl rfl)
    rw [hFd] at hper
    have hG : g (m.edge d) = u.edge (g d) := by
      change u.edge (f (m.edge (m.edge d))) = _
      rw [m.edge_edge, hFd]
    have hs₀ := after_map_on g (d := d) (cy := cy) (fun a ha h =>
      across_inj hf₀ hfront.valid (List.mem_flatten.mpr ⟨cy, hc, ha⟩)
        (List.mem_flatten.mpr ⟨cy, hc, hm⟩) h)
    have hz (hg : d ∈ e.sides) :
        (gluingFront (g d) (cy.map g)).length = (gluingFront d cy).length ∧
        (gluingBack (g d) (cy.map g)).length = (gluingBack d cy).length := by
      have ho := hfront.opposite_mem hc hm hg
      have HH := chop_map_on g (m.edge d) (after d cy) (fun a ha hh => by
        have ha' : a ∈ cy := by
          have hh' := List.mem_cons_of_mem d ha
          rwa [cons_after hm, List.mem_rotate] at hh'
        exact across_inj hf₀ hfront.valid (List.mem_flatten.mpr ⟨cy, hc, ha'⟩)
          (List.mem_flatten.mpr ⟨cy, hc, ho⟩) hh)
      simp only [gluingFront, gluingBack, hs₀, ← hG, HH.1, HH.2, List.length_map, List.length_drop,
        and_self]

    refine ⟨Hnext, hu, List.mem_map_of_mem hm, hEuler, hper, ?_, hz⟩
    intro hop
    rw [hs₀, ← hG]
    exact List.mem_map_of_mem hop
  cases h with
  | discovery hd hc hm hf hcy hface =>
    obtain ⟨hd', hc', hm', hg, hper, _, _⟩ :=
      H _ _ hd (hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)) hm
    obtain ⟨l, r, hr⟩ := List.append_of_mem hc'
    refine .discovery hd' hr hm' (hg.not.mp hf) (by rwa [List.length_map]) ?_
    rwa [faceDeg_eq_period, ← hper, ← faceDeg_eq_period]
  | front hd hc hm hf hop ha hb =>
    obtain ⟨hd', hc', hm', hg, _, hop', hlen⟩ :=
      H _ _ hd (hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)) hm
    obtain ⟨l, r, hr⟩ := List.append_of_mem hc'
    obtain ⟨ha', hb'⟩ := hlen hf
    exact .front hd' hr hm' (hg.mp hf)
      (hop' hop) (ha'.trans ha) (hb'.trans hb)
  | back hd hc hm hf hop ha hb =>
    obtain ⟨hd', hc', hm', hg, _, hop', hlen⟩ :=
      H _ _ hd (hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)) hm
    obtain ⟨l, r, hr⟩ := List.append_of_mem hc'
    obtain ⟨ha', hb'⟩ := hlen hf
    exact .back hd' hr hm' (hg.mp hf)
      (hop' hop) (ha'.trans ha) (hb'.trans hb)

/-- A realized geometric word has exactly its exploration cylinder as fibre.
This applies also to infinite completions of the finite representative.
Existence of a representative for every admissible word is a separate step. -/
theorem realized_word_iff_history_cylinder {m u : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (hp : m.perimeter = u.perimeter)
    (n : ℕ) (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hm : ∀ i < n, RealizedLetter (m := m) A i (P i) (P (i + 1)) (word i)) :
    (∀ i < n, RealizedLetter (m := u) A i (P i) (P (i + 1)) (word i)) ↔
      (A.explore m n).Same (A.explore u n) := by
  constructor
  · exact same_history_of_realized_word A hp n P word hm
  · rintro ⟨f, hf⟩ i hi
    exact (hm i hi).transport (finite_history_prefix_iso A hi hf)

end GrowthFragmentationMartingales.T68
