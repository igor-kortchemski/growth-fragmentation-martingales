/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Graph.Distance
public import BGW.Multitype.TwoType.JansonStefansson
public import BGW.Tree.ContourVertices
public import BGW.Tree.Height
public import BGW.Tree.SimplyGenerated
public import BGW.Tree.VertexFinite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.NatCard
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.SplitIfs
public import GrowthFragmentationMartingales.Proofs.P61.MobileBijectionBase

/-!
# BDG/JS enumeration for the marked-face count, second part

Continuation of `MobileBijectionBase`, split only to keep each file under 10,000 lines.
-/

@[expose] public section

noncomputable section
open BGW

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxReconstruction.
/-!
# Transport of the inverse incidence construction

Relabelling darts transports the vertex graph, the distance descents, the ordered list
of incidences, and the enumeration obtained by traversing those incidences.
-/

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal
namespace GrowthFragmentationMartingales.P61.Mobile

def orbitEquiv {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g := by
  have h' : ∀ d, e.symm (g d) = f (e.symm d) := by
    intro d
    apply e.injective
    simpa using (h (e.symm d)).symm
  exact ⟨orbitMap e h, orbitMap e.symm h', orbitMap_symm e h h', orbitMap_symm e.symm h' h⟩

theorem facePerm_congr {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) (d : Fin (2 * m)) :
    e (facePerm R d) = facePerm S (e d) := by
  change e (R.vertex (R.edge d)) = S.vertex (S.edge (e d))
  rw [hσ, hα]

def rawDistance {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : ℤ :=
  ((mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex d) R.point : ℤ)

def isDescent {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : Bool :=
  decide (rawDistance R d = rawDistance R (R.rotation.edge d) + 1)

def rawRootSign {m : ℕ} (R : RawOrientedPointedMap m) : Bool :=
  isDescent R R.rootDart

def rawRootSource {m : ℕ} (R : RawOrientedPointedMap m) : Fin (2 * m) :=
  if rawRootSign R then R.rootDart else R.rotation.edge R.rootDart

def dartCycle {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) : List (Fin D) :=
  d :: (((List.range (D - 1)).map (fun i => p^[i + 1] d)).takeWhile (· != d))

-- The face cycle runs backwards from the ascending partner. Each ascent supplies
-- the incidence to its higher endpoint, represented by its descending partner.
def rawMobileChildren {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) : List (Fin (2 * m)) :=
  let incidences :=
    if white then (dartCycle R.rotation.vertex d).filter (isDescent R)
    else ((dartCycle (facePerm R.rotation).symm (R.rotation.edge d)).map
      (fun e => R.rotation.edge e)).filter (isDescent R)
  if root then incidences else incidences.drop 1

structure RawMobileData (m : ℕ) where
  tree : PlaneTree
  contourDarts : List (Fin (2 * m))

-- Each incidence is traversed twice, once when entering the child and once when leaving it.
-- A path in the incidence tree uses at most m edges.
def rawMobileDataAux {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → RawMobileData m
  | 0, _, _, _ => ⟨PlaneTree.leaf, []⟩
  | fuel + 1, root, white, d =>
    let cs := (rawMobileChildren R root white d).map fun c =>
      (c, rawMobileDataAux R fuel false (!white) c)
    ⟨PlaneTree.node (cs.map fun c => c.2.tree),
      cs.flatMap fun c => [c.1] ++ c.2.contourDarts ++ [c.1]⟩

def rawMobileData {m : ℕ} (R : RawOrientedPointedMap m) : RawMobileData m :=
  rawMobileDataAux R m true true (rawRootSource R)

def rawExpandedMobile {m : ℕ} (R : RawOrientedPointedMap m) : PlaneTree :=
  (rawMobileData R).tree

theorem mapColor_constant {m : ℕ} (R : BDGJSRotationSystem m)
    (c : Fin (2 * m) → Bool) (hσ : ∀ d, c (R.vertex d) = c d)
    {d e : Fin (2 * m)} (h : R.vertex.SameCycle d e) : c d = c e := by
  obtain ⟨i, hi⟩ := h
  rw [← hi]
  suffices hc : ∀ (i : ℤ) (d : Fin (2 * m)), c ((R.vertex ^ i) d) = c d by
    exact (hc i d).symm
  intro i d
  induction i using Int.induction_on generalizing d with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hσ]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    change c (R.vertex.symm d) = c d
    rw [← hσ (R.vertex.symm d), R.vertex.apply_symm_apply]

theorem mapDistance_step {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    rawDistance R d = rawDistance R (R.rotation.edge d) + 1 ∨
      rawDistance R (R.rotation.edge d) = rawDistance R d + 1 := by
  let G := mapSimpleGraph R.rotation
  let a := orbit R.rotation.vertex d
  let b := orbit R.rotation.vertex (R.rotation.edge d)
  have hab : G.Adj a b := ⟨d, rfl, rfl⟩
  obtain ⟨c, hα, hσ⟩ := R.rotation.bipartite
  let C : OrbitClass R.rotation.vertex → Bool :=
    Quotient.lift c (fun _ _ h => mapColor_constant R.rotation c hσ h)
  have hflip {v w} (h : G.Adj v w) : C w = !C v := by
    obtain ⟨e, rfl, rfl⟩ := h
    exact hα e
  have hwalk {v w} (p : G.Walk v w) : C v = Bool.xor (C w) (p.length % 2 == 1) := by
    induction p with
    | nil => cases C _ <;> rfl
    | @cons v w z hv p ih =>
      have hcv : C v = !C w := hflip hv.symm
      rw [hcv, ih, SimpleGraph.Walk.length_cons]
      have hpar : ((p.length + 1) % 2 == 1) = !(p.length % 2 == 1) := by
        by_cases h : p.length % 2 = 1
        · have h' : (p.length + 1) % 2 = 0 := by omega
          simp [h, h']
        · have h' : (p.length + 1) % 2 = 1 := by omega
          simp [h, h']
      rw [hpar]
      cases C z <;> cases (p.length % 2 == 1) <;> rfl
  have hc := mapSimpleGraph_connected R.rotation
  have hdist (v) : C v = Bool.xor (C R.point) (G.dist v R.point % 2 == 1) := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v R.point
    rw [← hp]
    exact hwalk p
  have hne : G.dist a R.point ≠ G.dist b R.point := by
    intro h
    have he : C a = C b := (hdist a).trans (h ▸ (hdist b).symm)
    have hf := hflip hab
    rw [← he] at hf
    cases heq : C a <;> simp [heq] at hf
  have hone : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
  have hrev : G.dist b a = 1 := (SimpleGraph.dist_comm).trans hone
  have h₁ : G.dist a R.point ≤ G.dist a b + G.dist b R.point := hc.dist_triangle
  have h₂ : G.dist b R.point ≤ G.dist b a + G.dist a R.point := hc.dist_triangle
  rw [hone] at h₁
  rw [hrev] at h₂
  change (G.dist a R.point : ℤ) = (G.dist b R.point : ℤ) + 1 ∨
    (G.dist b R.point : ℤ) = (G.dist a R.point : ℤ) + 1
  omega

theorem rawRootSource_isDescent {m : ℕ} (R : RawOrientedPointedMap m) :
    isDescent R (rawRootSource R) = true := by
  unfold rawRootSource rawRootSign
  cases h : isDescent R R.rootDart with
  | true => exact h
  | false =>
    have hn := of_decide_eq_false (show
      decide (rawDistance R R.rootDart = rawDistance R (R.rotation.edge R.rootDart) + 1) =
        false from h)
    have hd := (mapDistance_step R R.rootDart).resolve_left hn
    change decide (rawDistance R (R.rotation.edge R.rootDart) =
      rawDistance R (R.rotation.edge (R.rotation.edge R.rootDart)) + 1) = true
    rw [R.rotation.edge_involutive]
    exact decide_eq_true hd

theorem rawRootChildren_head {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawMobileChildren R true true (rawRootSource R)).head? = some (rawRootSource R) := by
  simp only [rawMobileChildren, dartCycle, List.filter_cons, rawRootSource_isDescent,
    ite_true, List.head?_cons]

theorem rawRootContour_head {m : ℕ} (R : RawOrientedPointedMap m) (hm : 0 < m) :
    (rawMobileData R).contourDarts.head? = some (rawRootSource R) := by
  obtain ⟨cs, hcs⟩ := List.head?_eq_some_iff.mp (rawRootChildren_head R)
  have h (fuel : ℕ) (hf : 0 < fuel) :
      (rawMobileDataAux R fuel true true (rawRootSource R)).contourDarts.head? =
        some (rawRootSource R) := by
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hf).elim
    | succ k => simp [rawMobileDataAux, hcs]
  exact h m hm

theorem mapDistance_eq_potential {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (z : V → ℤ) (p : V) (hp : z p = 0) (hnonneg : ∀ v, 0 ≤ z v)
    (hstep : ∀ v w, G.Adj v w → z v ≤ z w + 1)
    (hdescent : ∀ v, v ≠ p → ∃ w, G.Adj v w ∧ z v = z w + 1)
    (v : V) : (G.dist v p : ℤ) = z v := by
  have hwalk {a b} (w : G.Walk a b) : z a ≤ z b + w.length := by
    induction w with
    | nil => simp
    | @cons a b c hab w ih =>
      have h := hstep a b hab
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v p
  have hlow := hwalk w
  rw [hp, hw, zero_add] at hlow
  have hu (k : ℕ) : ∀ u, (z u).toNat = k → (G.dist u p : ℤ) ≤ z u := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hku
      by_cases hup : u = p
      · subst u
        simp [hp]
      · obtain ⟨s, hs, hsz⟩ := hdescent u hup
        have hlt : (z s).toNat < k := by
          have hns := hnonneg s
          omega
        have hbound := ih (z s).toNat hlt s rfl
        have htri : G.dist u p ≤ G.dist u s + G.dist s p := hc.dist_triangle
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hs] at htri
        omega
  exact le_antisymm (hu _ v rfl) hlow

def vertexRotationIso {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    mapSimpleGraph R ≃g mapSimpleGraph S := by
  let E : OrbitClass R.vertex ≃ OrbitClass S.vertex := orbitEquiv e hσ
  refine { toEquiv := E, map_rel_iff' := ?_ }
  intro a b
  change mapAdj S (E a) (E b) ↔ mapAdj R a b
  constructor
  · rintro ⟨d, ha, hb⟩
    refine ⟨e.symm d, E.injective ?_, E.injective ?_⟩
    · change orbit S.vertex (e (e.symm d)) = E a
      simpa only [Equiv.apply_symm_apply] using ha
    · change orbit S.vertex (e (R.edge (e.symm d))) = E b
      rw [hα, Equiv.apply_symm_apply]
      exact hb
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨e d, rfl, ?_⟩
    change orbit S.vertex (S.edge (e d)) = orbit S.vertex (e (R.edge d))
    rw [hα]

theorem graphIso_dist {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (e : G ≃g H) (hG : G.Connected) (hH : H.Connected) (a b : A) :
    H.dist (e a) (e b) = G.dist a b := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (e a) (e b)
  apply le_antisymm
  · have h : H.dist (e a) (e b) ≤ (p.map e.toHom).length :=
      H.dist_le (p.map e.toHom)
    simpa only [SimpleGraph.Walk.length_map, hp] using h
  · have h : G.dist (e.symm (e a)) (e.symm (e b)) ≤ (q.map e.symm.toHom).length :=
      G.dist_le (q.map e.symm.toHom)
    simpa only [RelIso.symm_apply_apply, SimpleGraph.Walk.length_map, hq] using h

theorem rawDistance_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (d : Fin (2 * m)) :
    rawDistance R d = rawDistance S (e d) := by
  let E := vertexRotationIso e hα hσ
  have h := graphIso_dist E (mapSimpleGraph_connected _) (mapSimpleGraph_connected _)
    (orbit R.rotation.vertex d) R.point
  change (mapSimpleGraph S.rotation).dist (orbit S.rotation.vertex (e d))
    (orbitMap e hσ R.point) = (mapSimpleGraph R.rotation).dist _ _ at h
  rw [hp] at h
  exact congrArg Int.ofNat h.symm

theorem isDescent_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (d : Fin (2 * m)) :
    isDescent R d = isDescent S (e d) := by
  unfold isDescent
  rw [rawDistance_congr e hα hσ hp d,
    rawDistance_congr e hα hσ hp (R.rotation.edge d), hα]

theorem dartCycle_map {D : ℕ} {p q : Equiv.Perm (Fin D)} (e : Equiv.Perm (Fin D))
    (h : ∀ a, e (p a) = q (e a)) (d : Fin D) :
    (dartCycle p d).map e = dartCycle q (e d) := by
  have hs : Function.Semiconj e p q := h
  have hmap : (List.range (D - 1)).map (fun k => q^[k + 1] (e d)) =
      ((List.range (D - 1)).map (fun k => p^[k + 1] d)).map e :=
    by rw [List.map_map]; exact List.map_congr_left (fun k _ => (hs.iterate_right (k + 1) d).symm)
  have hn (a : Fin D) : (e a != e d) = (a != d) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, bne_iff_ne]
    exact not_congr e.injective.eq_iff
  simp only [dartCycle, List.map_cons, hmap, List.takeWhile_map, Function.comp_def, hn]

theorem rawMobileChildren_iso {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileChildren R root white d).map e = rawMobileChildren S root white (e d) := by
  have hf : ∀ a, e ((facePerm R.rotation).symm a) = (facePerm S.rotation).symm (e a) := by
    intro a
    apply (facePerm S.rotation).injective
    rw [← facePerm_congr e hα hσ,
      (facePerm R.rotation).apply_symm_apply, (facePerm S.rotation).apply_symm_apply]
  have hd (l : List (Fin (2 * m))) :
      (l.filter (isDescent R)).map e = (l.map e).filter (isDescent S) := by
    rw [List.filter_map]
    apply congrArg (List.map e)
    apply List.filter_congr
    intro a _
    exact isDescent_congr e hα hσ hp a
  have hm (l : List (Fin (2 * m))) :
      (l.map (fun d => R.rotation.edge d)).map e = (l.map e).map S.rotation.edge := by
    simp only [List.map_map, Function.comp_def, hα]
  cases white <;> cases root <;>
    simp only [rawMobileChildren, Bool.false_eq_true, reduceIte, List.map_drop, hd, hm,
      dartCycle_map e hσ, dartCycle_map e hf, hα]

theorem rawMobileDataAux_iso {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (fuel : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R fuel root white d).tree =
      (rawMobileDataAux S fuel root white (e d)).tree ∧
    (rawMobileDataAux R fuel root white d).contourDarts.map e =
      (rawMobileDataAux S fuel root white (e d)).contourDarts := by
  induction fuel generalizing root white d with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hc := rawMobileChildren_iso e hα hσ hp root white d
    simp only [rawMobileDataAux, ← hc, List.map_map, List.flatMap_map, Function.comp_def]
    constructor
    · congr 1
      exact List.map_congr_left (fun a _ => (ih false (!white) a).1)
    · rw [List.map_flatMap]
      apply List.flatMap_congr
      intro a _
      simp only [List.map_append, List.map_singleton, (ih false (!white) a).2]

theorem rawMobileDataAux_length_add_two {m : ℕ} (R : RawOrientedPointedMap m)
    (fuel : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R fuel root white d).contourDarts.length + 2 =
      2 * (rawMobileDataAux R fuel root white d).tree.size := by
  induction fuel generalizing root white d with
  | zero => simp [rawMobileDataAux]
  | succ fuel ih =>
    simp only [rawMobileDataAux, PlaneTree.size_node, List.length_flatMap, List.map_map]
    let length (c : Fin (2 * m)) :=
      ([c] ++ (rawMobileDataAux R fuel false (!white) c).contourDarts ++ [c]).length
    let size (c : Fin (2 * m)) := (rawMobileDataAux R fuel false (!white) c).tree.size
    have hsum (cs : List (Fin (2 * m))) :
        (cs.map length).sum = 2 * (cs.map size).sum := by
      induction cs with
      | nil => rfl
      | cons c cs hc =>
        simp only [List.map_cons, List.sum_cons]
        have h := ih false (!white) c
        have hl : length c =
            (rawMobileDataAux R fuel false (!white) c).contourDarts.length + 2 := by
          simp only [length, List.length_append, List.length_cons, List.length_nil]
          omega
        have hsize : size c = (rawMobileDataAux R fuel false (!white) c).tree.size := rfl
        omega
    change ((rawMobileChildren R root white d).map length).sum + 2 =
      2 * (1 + ((rawMobileChildren R root white d).map size).sum)
    rw [hsum]
    omega

-- Connectedness propagates an isomorphism's prescribed root image to every dart.
def RootedDartIso {m : ℕ} (R S : RawOrientedRootedMap m)
    (e : Equiv.Perm (Fin (2 * m))) : Prop :=
  (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
  (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧ e R.rootDart = S.rootDart

theorem rootedDartIso_unique {m : ℕ} {R S : RawOrientedRootedMap m}
    {e f : Equiv.Perm (Fin (2 * m))}
    (he : RootedDartIso R S e) (hf : RootedDartIso R S f) : e = f := by
  apply Equiv.ext
  intro d
  obtain ⟨gs, hgs, hd⟩ := R.rotation.connected R.rootDart d
  have hstep (g : Equiv.Perm (Fin (2 * m))) (hg : g ∈ gs)
      (x : Fin (2 * m)) (hx : e x = f x) : e (g x) = f (g x) := by
    rcases hgs g hg with rfl | rfl | rfl | rfl
    · rw [he.1, hf.1, hx]
    · apply S.rotation.edge.injective
      rw [← he.1, ← hf.1]
      simp only [Equiv.apply_symm_apply, hx]
    · rw [he.2.1, hf.2.1, hx]
    · apply S.rotation.vertex.injective
      rw [← he.2.1, ← hf.2.1]
      simp only [Equiv.apply_symm_apply, hx]
  have hfold : ∀ (l : List (Equiv.Perm (Fin (2 * m)))) (x : Fin (2 * m)),
      l ⊆ gs → e x = f x →
        e (l.foldl (fun x g => g x) x) = f (l.foldl (fun x g => g x) x) := by
    intro l
    induction l with
    | nil => intro x hl hx; simpa using hx
    | cons g l ih =>
      intro x hl hx
      simp only [List.foldl_cons]
      apply ih
      · exact fun a ha => hl (List.mem_cons_of_mem g ha)
      · exact hstep g (hl List.mem_cons_self) x hx
  rw [← hd]
  exact hfold gs R.rootDart (fun _ h => h) (he.2.2.trans hf.2.2.symm)

def chooseRawPoint {m : ℕ} (R : RawOrientedRootedMap m)
    (p : OrbitClass R.rotation.vertex) : RawOrientedPointedMap m :=
  ⟨R.rotation, R.rootDart, p⟩

theorem chooseRawPoint_injective {m : ℕ} (R : RawOrientedRootedMap m) :
    Function.Injective (fun p => OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p)) := by
  intro p q h
  obtain ⟨e, hα, hσ, hr, hp⟩ := OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp h
  have he : e = Equiv.refl _ := rootedDartIso_unique (R := R) (S := R)
    ⟨hα, hσ, hr⟩ ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  subst e
  exact (orbitMap_refl p).symm.trans hp

def forgetPoint_rawFibreEquiv {m : ℕ} (R : RawOrientedRootedMap m) :
    OrbitClass R.rotation.vertex ≃
      {P : OrientedRootedPointedBipartiteMap m // forgetPoint P = .ofRaw R} := by
  let f (p : OrbitClass R.rotation.vertex) :
      {P : OrientedRootedPointedBipartiteMap m // forgetPoint P = .ofRaw R} :=
    ⟨OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p), rfl⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => chooseRawPoint_injective R (congrArg Subtype.val h), ?_⟩
  rintro ⟨P, h⟩
  revert h
  refine Quotient.inductionOn P ?_
  intro S h
  change OrientedRootedBipartiteMap.ofRaw S.forgetPoint = .ofRaw R at h
  obtain ⟨e, hα, hσ, hr⟩ := OrientedRootedBipartiteMap.ofRaw_eq_iff.mp h
  refine ⟨orbitMap e hσ S.point, Subtype.ext ?_⟩
  exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr ⟨e, hα, hσ, hr, rfl⟩).symm

theorem wellLabelled_ext_address {L M : WellLabelledPlaneTree}
    (ht : L.tree = M.tree)
    (hlabel : ∀ a (ha : L.tree.IsVertex a) (hb : M.tree.IsVertex a),
      L.label ⟨a, ha⟩ = M.label ⟨a, hb⟩) : L = M := by
  cases L with
  | mk t l lr lf ls ll =>
    cases M with
    | mk s k kr kf ks kl =>
      cases ht
      have he : l = k := funext (fun u => hlabel u.1 u.2 u.2)
      cases he
      rfl

theorem dfs_index_eq {t s : PlaneTree} (ht : t = s) (a : List ℕ)
    (ha : t.IsVertex a) (hb : s.IsVertex a) :
    (t.dfsEquiv.symm ⟨a, ha⟩).1 = (s.dfsEquiv.symm ⟨a, hb⟩).1 := by
  subst s
  rfl

noncomputable def uniformFinitePMF (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  BGW.Probability.weightedFinitePMFNNReal (fun _ : X => 1)
    (by simpa using (Fintype.card_pos : 0 < Fintype.card X))

theorem uniformFinitePMF_apply (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    uniformFinitePMF X x = (Nat.card X : ℝ≥0∞)⁻¹ := by
  rw [uniformFinitePMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, Nat.card_eq_fintype_card]
  simp

theorem uniformFinitePMF_map_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (uniformFinitePMF X).map e = uniformFinitePMF Y := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype]
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left rfl, uniformFinitePMF_apply, uniformFinitePMF_apply, Nat.card_congr e]
  · intro b _ hb
    exact ite_eq_right (fun he => hb (e.injective he.symm))
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

noncomputable def rawUniformPointPMF {m : ℕ}
    (R : RawOrientedRootedMap m) : PMF (OrientedRootedPointedBipartiteMap m) := by
  classical
  letI : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  letI : Nonempty (OrbitClass R.rotation.vertex) :=
    ⟨orbit R.rotation.vertex R.rootDart⟩
  exact (uniformFinitePMF (OrbitClass R.rotation.vertex)).map fun point =>
    OrientedRootedPointedBipartiteMap.ofRaw
      ({ rotation := R.rotation, rootDart := R.rootDart, point := point } :
        RawOrientedPointedMap m)

theorem rawUniformPointPMF_iso {m : ℕ}
    {R S : RawOrientedRootedMap m} (h : RawOrientedRootedMapIso R S) :
    rawUniformPointPMF R = rawUniformPointPMF S := by
  classical
  obtain ⟨e, hα, hσ, hr⟩ := h
  let E : OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex := orbitEquiv e hσ
  let _ : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  let _ : Fintype (OrbitClass S.rotation.vertex) := Fintype.ofFinite _
  let _ : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
  let _ : Nonempty (OrbitClass S.rotation.vertex) := ⟨orbit S.rotation.vertex S.rootDart⟩
  let fR (p) := OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p)
  let fS (p) := OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint S p)
  have hf : fR = fS ∘ E := by
    funext p
    exact OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr ⟨e, hα, hσ, hr, rfl⟩
  change (uniformFinitePMF _).map fR = (uniformFinitePMF _).map fS
  rw [hf, ← PMF.map_comp, uniformFinitePMF_map_equiv E]

theorem rawUniformPointPMF_apply {m : ℕ} (R : RawOrientedRootedMap m)
    (P : OrientedRootedPointedBipartiteMap m) :
    rawUniformPointPMF R P = (by
      classical
      exact if forgetPoint P = OrientedRootedBipartiteMap.ofRaw R then
        (Nat.card (OrbitClass R.rotation.vertex) : ℝ≥0∞)⁻¹ else 0) := by
  classical
  let _ : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  let _ : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
  let f (p) := OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p)
  have hfst (p) : forgetPoint (f p) = OrientedRootedBipartiteMap.ofRaw R := rfl
  change (uniformFinitePMF _ |>.map f) P = _
  rw [PMF.map_apply, tsum_fintype]
  by_cases h : forgetPoint P = OrientedRootedBipartiteMap.ofRaw R
  · obtain ⟨p, hp⟩ := (forgetPoint_rawFibreEquiv R).surjective ⟨P, h⟩
    have he : f p = P := congrArg Subtype.val hp
    rw [ite_eq_left h, Finset.sum_eq_single p]
    · rw [ite_eq_left he.symm, uniformFinitePMF_apply]
    · intro b _ hb
      exact ite_eq_right (fun hb' => hb (chooseRawPoint_injective R (hb'.symm.trans he.symm)))
    · intro hp
      exact (hp (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun p _ =>
      ite_eq_right (fun he => h ((congrArg forgetPoint he).trans (hfst p))))

theorem forgetPoint_vertexCount {m : ℕ} (P : OrientedRootedPointedBipartiteMap m) :
    unpointedVertexCount (forgetPoint P) = orientedVertexCount P := by
  induction P using Quotient.inductionOn with
  | _ R => rfl

def forgetPointCell {n K : ℕ} (P : OrientedPointedMapCell n K) :
    OrientedRootedMapCell n K :=
  ⟨forgetPoint P.1, (forgetPoint_vertexCount P.1).trans P.2⟩

def forgetPointCell_fibreEquiv {n K : ℕ} (M : OrientedRootedMapCell n K) :
    {P : OrientedPointedMapCell n K // forgetPointCell P = M} ≃
      {P : OrientedRootedPointedBipartiteMap (n - 1) // forgetPoint P = M.1} where
  toFun P := ⟨P.1.1, congrArg Subtype.val P.2⟩
  invFun P := ⟨⟨P.1, (forgetPoint_vertexCount P.1).symm.trans
    ((congrArg unpointedVertexCount P.2).trans M.2)⟩, Subtype.ext P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped OrientedPointedMapCell OrientedRootedMapCell

theorem sum_weight_forgetPointCell {n K : ℕ} (W : OrientedRootedMapCell n K → ℝ≥0)
    (h : ∀ M : OrientedRootedMapCell n K, Nat.card
      {P : OrientedRootedPointedBipartiteMap (n - 1) // forgetPoint P = M.1} = K + 1) :
    ∑ P : OrientedPointedMapCell n K, W (forgetPointCell P) =
      (K + 1) * ∑ M : OrientedRootedMapCell n K, W M := by
  classical
  let e := Equiv.sigmaFiberEquiv (forgetPointCell (n := n) (K := K))
  calc
    _ = ∑ z, W (forgetPointCell (e z)) :=
      (Equiv.sum_comp e (fun P => W (forgetPointCell P))).symm
    _ = ∑ M : OrientedRootedMapCell n K,
        ∑ P : {P : OrientedPointedMapCell n K // forgetPointCell P = M}, W M := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro M _
      exact Finset.sum_congr rfl fun P _ => congrArg W P.2
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      have hcard : Fintype.card {P : OrientedPointedMapCell n K // forgetPointCell P = M} =
          K + 1 :=
        (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (forgetPointCell_fibreEquiv M))).trans
          (h M)
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxBridgeLaw.
/-!
# Bridge choices and the signed weight law

Labels reconstruct from their increments along addresses. A finite equivalence with
uniform choices above each shape transfers the corresponding weighted law.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal LabelBridge

theorem labelOfChoices_labelBridgeAt (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    labelOfChoices (labelBridgeAt L) u = L.label u := by
  obtain ⟨a, ha⟩ := u
  induction a using List.reverseRecOn with
  | nil => rw [labelOfChoices_root, L.label_root]
  | append_singleton a i ih =>
    let u : L.tree.Vertex := ⟨a, ha.prefix⟩
    let j : Fin (outdegree u) := ⟨i, (isVertex_append_singleton_iff (fringe_subtree u) i).mp ha⟩
    change labelOfChoices (labelBridgeAt L) (childVertex u j) = L.label (childVertex u j)
    let v : InternalVertex L.tree := ⟨u, j.pos⟩
    rw [labelOfChoices_child, ih u.2]
    have he := (labelBridgeAt_value L v).2 j
    change L.label u + (labelBridgeAt L v).value j.succ = L.label (childVertex u j)
    rw [he]
    change L.label u + (L.label (childVertex u j) - L.label u) = _
    omega

-- Adapted from BGW.RandomMaps.card_BridgeChoices_product.
theorem card_BridgeChoices_product (t : PlaneTree) :
    (Nat.card (BridgeChoices t) : ℝ≥0) =
      ∏ u : t.Vertex, (Nat.card (LabelBridge (outdegree u)) : ℝ≥0) := by
  classical
  rw [Nat.card_pi, Nat.cast_prod]
  let a (u : t.Vertex) := (Nat.card (LabelBridge (outdegree u)) : ℝ≥0)
  change (∏ u : InternalVertex t, a u.1) = ∏ u : t.Vertex, a u
  calc
    _ = ∏ u ∈ Finset.univ.filter ((0 < ·) ∘ outdegree), a u := by
      symm
      exact Finset.prod_subtype _ (fun _ => by simp) _
    _ = _ := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro u _
      by_cases h : 0 < outdegree u
      · simp [h]
      · have hz : outdegree u = 0 := by omega
        simp only [Function.comp_apply, a, hz, card_labelBridge_zero, Nat.cast_one, ite_self]

def labelledOfBridges {t : PlaneTree} (b : BridgeChoices t) : WellLabelledPlaneTree where
  tree := t
  label := labelOfChoices b
  label_root := labelOfChoices_root b
  label_first := labelOfChoices_first b
  label_step := labelOfChoices_step b
  label_last := labelOfChoices_last b

theorem labelBridgeAt_labelledOfBridges {t : PlaneTree} (b : BridgeChoices t) :
    labelBridgeAt (labelledOfBridges b) = b := by
  funext u
  change InternalVertex t at u
  apply labelBridge_ext_values
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (labelBridgeAt_value (labelledOfBridges b) u).1.trans (b u).start.symm
  · rw [(labelBridgeAt_value (labelledOfBridges b) u).2 i]
    change labelOfChoices b (childVertex u.1 i) - labelOfChoices b u.1 = _
    exact sub_eq_iff_eq_add.mpr ((labelOfChoices_child (t := t) b u.1 i).trans (add_comm _ _))

-- Adapted from BGW.RandomMaps.bridgeSignEquiv.
def bridgeSignEquiv (n K : ℕ) :
    (Σ s : {t : PlaneTree // t.size = n ∧ t.degreeCount 0 = K}, BridgeChoices s.1 × Bool) ≃
      OrientedLabelledMobileCell n K where
  toFun x := (⟨labelledOfBridges x.2.1, x.1.2⟩, x.2.2)
  invFun x := ⟨⟨x.1.1.tree, x.1.2⟩, labelBridgeAt x.1.1, x.2⟩
  left_inv := by
    rintro ⟨s, b, ε⟩
    change (⟨s, labelBridgeAt (labelledOfBridges b), ε⟩ :
      Σ s : {t : PlaneTree // t.size = n ∧ t.degreeCount 0 = K}, BridgeChoices s.1 × Bool) = _
    rw [labelBridgeAt_labelledOfBridges]
  right_inv := by
    rintro ⟨⟨L, hL⟩, ε⟩
    have he : labelledOfBridges (labelBridgeAt L) = L := by
      apply wellLabelled_ext_address (L := labelledOfBridges (labelBridgeAt L)) (M := L) rfl
      intro a _ hb
      exact labelOfChoices_labelBridgeAt L ⟨a, hb⟩
    exact Prod.ext (Subtype.ext he) rfl

/-- Under the signed-choice atom identity, total target mass is twice total source mass. -/
theorem sum_signed_choices {S X : Type*} {B : S → Type*}
    [Fintype S] [Fintype X] [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]
    (e : (Σ s, B s × Bool) ≃ X) (W : S → ℝ≥0) (V : X → ℝ≥0)
    (h : ∀ a, W a.1 = V (e a) * Nat.card (B a.1)) :
    ∑ x, V x = 2 * ∑ s, W s := by
  have hv (s : S) (b : B s) (ε : Bool) : V (e ⟨s, b, ε⟩) = W s / Nat.card (B s) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := B s)).ne')).mpr
    exact (h ⟨s, b, ε⟩).symm
  rw [← Equiv.sum_comp e V, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hB : (Nat.card (B s) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := B s)).ne'
  rw [mul_left_comm, mul_div_cancel₀ _ hB, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.cast_ofNat]

theorem uniform_signed_choices_law {S X : Type*} {B : S → Type*}
    [Fintype S] [Fintype X] [∀ s, Fintype (B s)] [∀ s, Nonempty (B s)]
    (e : (Σ s, B s × Bool) ≃ X) (W : S → ℝ≥0) (V : X → ℝ≥0)
    (hW : 0 < ∑ s, W s) (hV : 0 < ∑ x, V x)
    (h : ∀ a, W a.1 = V (e a) * Nat.card (B a.1)) :
    (BGW.Probability.weightedFinitePMFNNReal W hW).bind (fun s =>
      (uniformFinitePMF (B s)).bind fun b =>
        (uniformFinitePMF Bool).map fun ε => e ⟨s, b, ε⟩) =
      BGW.Probability.weightedFinitePMFNNReal V hV := by
  classical
  let μ := BGW.Probability.weightedFinitePMFNNReal W hW
  let ν (s : S) := uniformFinitePMF (B s)
  let ρ := uniformFinitePMF Bool
  have hv (s : S) (b : B s) (ε : Bool) : V (e ⟨s, b, ε⟩) = W s / Nat.card (B s) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := B s)).ne')).mpr
    exact (h ⟨s, b, ε⟩).symm
  have hsum := sum_signed_choices e W V h
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  change μ.bind (fun s => (ν s).bind fun b => ρ.map fun ε => e ⟨s, b, ε⟩) (e a) = _
  calc
    _ = ∑' x : Σ s, B s × Bool, if e a = e x then μ x.1 * ν x.1 x.2.1 * ρ x.2.2 else 0 := by
      simp only [PMF.bind_apply, PMF.map_apply, ENNReal.tsum_sigma', ENNReal.tsum_prod']
      simp_rw [← ENNReal.tsum_mul_left, mul_ite, mul_zero, mul_assoc]
    _ = μ a.1 * ν a.1 a.2.1 * ρ a.2.2 := by
      rw [tsum_eq_single a (fun x hx => ite_eq_right (fun h => hx (e.injective h.symm))),
        ite_eq_left rfl]
    _ = _ := by
      dsimp only [μ, ν, ρ]
      rw [uniformFinitePMF_apply, uniformFinitePMF_apply, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool]
      unfold BGW.Probability.weightedFinitePMFNNReal
      rw [BGW.Probability.weightedFinitePMF_apply, BGW.Probability.weightedFinitePMF_apply,
        ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, hsum, h a,
        ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]
      have hB : (Nat.card (B a.1) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := B a.1)).ne'
      simp only [ENNReal.coe_natCast, ENNReal.div_eq_inv_mul]
      rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
      calc
        _ = (↑(∑ s, W s))⁻¹ * ↑(V (e a)) *
            ((Nat.card (B a.1) : ℝ≥0∞) * (Nat.card (B a.1) : ℝ≥0∞)⁻¹) *
              (2 : ℝ≥0∞)⁻¹ := by
          ac_rfl
        _ = _ := by
          rw [ENNReal.mul_inv_cancel hB (by simp), mul_one]
          ac_rfl

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxForward.
/-!
# Forward map insertion

The inserted rotations give a rooted pointed map. Its labels give the graph distance
and determine the orientation of the root dart.
-/

open BGW.PlaneTree
namespace GrowthFragmentationMartingales.P61.Mobile

/-- Actual expanded-contour corner insertion gives the rotation system directly. -/
noncomputable def bdgjsRawRotation {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) : BDGJSRotationSystem (n - 1) where
  edge := pairedDartPerm (n - 1)
  vertex := insertedCornerPermutation hn T
  edge_involutive := bdgjsRawRotation_edge_involutive (n - 1)
  edge_fixedPointFree := bdgjsRawRotation_edge_fixedPointFree (n - 1)
  bipartite := bdgjsRawRotation_bipartite hn T
  connected := bdgjsRawRotation_connected hn T
  genus_zero := bdgjsRawRotation_genus_zero hn T

/-- The raw rooted pointed map obtained by expanded-contour insertion. -/
noncomputable def bdgjsRawMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) : RawOrientedPointedMap (n - 1) where
  rotation := bdgjsRawRotation hn T
  rootDart := if ε then sourceDart ⟨0, by omega⟩ else targetDart ⟨0, by omega⟩
  point := orbit (bdgjsRawRotation hn T).vertex
    (targetDart
      (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1)
        (minimumSource T.1 (by have hs := T.2.1; omega))))

theorem bdgjsRawMap_vertexCount {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    rawVertexCount (bdgjsRawMap hn T ε).rotation = K + 1 := by
  change Nat.card (OrbitClass (insertedCornerPermutation hn T)) = K + 1
  rw [Nat.card_congr (insertedOrbitEquiv hn T), Finite.card_option, natCard_leaves, T.2.2]

theorem rawForwardPoint_none {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    insertedOrbitEquiv hn T (bdgjsRawMap hn T ε).point = none := by
  let hsize : 1 < T.1.tree.size := by have hs := T.2.1; omega
  let m := minimumSource T.1 hsize
  let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) m
  have hi : cellSource T i = m := Fin.ext rfl
  have hm := bdgjsSuccessor_none_iff T.1 m |>.mpr (minimumSource_minimal T.1 hsize)
  change cellDartVertex T (targetDart i) = none
  rw [cellDartVertex, cellCorner_target, cellSuccessor, hi, hm]
  rfl

theorem rawDistance_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (d : Fin (2 * (n - 1))) :
    rawDistance (bdgjsRawMap hn T ε) d =
      endpointLabel T.1 (cellDartVertex T d) - (minLabel T.1 - 1) := by
  let R := bdgjsRawMap hn T ε
  let E : OrbitClass R.rotation.vertex ≃ Option (LeafVertex T.1.tree) := insertedOrbitEquiv hn T
  let z (v : OrbitClass R.rotation.vertex) := endpointLabel T.1 (E v) - (minLabel T.1 - 1)
  have hE (d : Fin (2 * (n - 1))) : E (orbit R.rotation.vertex d) = cellDartVertex T d := rfl
  have hp : E R.point = none := rawForwardPoint_none hn T ε
  have hpz : z R.point = 0 := by unfold z; rw [hp]; exact sub_self _
  have hnonneg (v) : 0 ≤ z v := by
    unfold z
    cases E v with
    | none => exact le_of_eq (sub_self _).symm
    | some u =>
      have h : minLabel T.1 ≤ T.1.label u.1 := Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩)
      change 0 ≤ T.1.label u.1 - (minLabel T.1 - 1)
      omega
  have hstep (i : Fin (n - 1)) :
      z (orbit R.rotation.vertex (sourceDart i)) =
        z (orbit R.rotation.vertex (targetDart i)) + 1 := by
    unfold z
    rw [hE, hE]
    have h := endpointLabel_dartStep hn T i
    omega
  apply mapDistance_eq_potential (mapSimpleGraph_connected R.rotation) z R.point hpz hnonneg
  · rintro _ _ ⟨a, rfl, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := source_or_target a
    · rw [show R.rotation.edge (sourceDart i) = targetDart i from paired_source i]
      exact (hstep i).le
    · rw [show R.rotation.edge (targetDart i) = sourceDart i from paired_target i, hstep]
      omega
  · intro v hv
    cases he : E v with
    | none => exact (hv (E.injective (he.trans hp.symm))).elim
    | some u =>
      obtain ⟨i, hi⟩ := endpoint_has_source hn T u
      have hv' : orbit R.rotation.vertex (sourceDart i) = v := E.injective (hi.trans he.symm)
      refine ⟨orbit R.rotation.vertex (targetDart i), ⟨sourceDart i, hv', ?_⟩, ?_⟩
      · exact congrArg (orbit R.rotation.vertex) (paired_source i)
      · rw [← hv', hstep]

theorem rawRootSign_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    rawRootSign (bdgjsRawMap hn T ε) = ε := by
  let i : Fin (n - 1) := ⟨0, by omega⟩
  let R := bdgjsRawMap hn T ε
  have hs : rawDistance R (sourceDart i) = rawDistance R (targetDart i) + 1 := by
    rw [rawDistance_forward, rawDistance_forward]
    have h := endpointLabel_dartStep hn T i
    omega
  unfold rawRootSign isDescent
  cases ε with
  | false =>
    change decide (rawDistance R (targetDart i) =
      rawDistance R (pairedDartPerm (n - 1) (targetDart i)) + 1) = false
    rw [paired_target]
    exact decide_eq_false (by omega)
  | true =>
    change decide (rawDistance R (sourceDart i) =
      rawDistance R (pairedDartPerm (n - 1) (sourceDart i)) + 1) = true
    rw [paired_source]
    exact decide_eq_true hs

noncomputable def bdgjsMapFunction {n K : ℕ} (hn : 2 ≤ n) :
    OrientedLabelledMobileCell n K → OrientedPointedMapCell n K :=
  fun x => ⟨OrientedRootedPointedBipartiteMap.ofRaw (bdgjsRawMap hn x.1 x.2),
    bdgjsRawMap_vertexCount hn x.1 x.2⟩

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxGeometry.
/-!
# Geometry under relabelling of darts

The edge, face, and non-point vertex equivalences and their incidences transport
along a rooted pointed dart isomorphism.
-/

open BGW.PlaneTree
namespace GrowthFragmentationMartingales.P61.Mobile

def rawMobileGeometry {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1)) (src : Fin (n - 1) → Fin (2 * (n - 1))) : Prop :=
    ∃ (e : Fin (n - 1) ≃ OrbitClass R.rotation.edge)
      (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation))
      (v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
      (∀ u,
        let j := T.1.tree.dfsEquiv.symm u.1
        let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
        f u = orbit (facePerm R.rotation) (R.rotation.edge (src i))) ∧
      (∀ u, Nat.card {d // orbit (facePerm R.rotation) d = f u} = 2 * outdegree u.1) ∧
      (∀ u, shiftedLabel T.1 u.1 =
        ((mapSimpleGraph R.rotation).dist (v u).1 R.point : ℤ)) ∧
      (∀ i : Fin (n - 1),
        let d := src i
        let a : Fin (T.1.tree.size - 1) := ⟨i.1, by have h := T.2.1; omega⟩
        let source := (v (rightmostLeafProjection T.1 ⟨a.1, by omega⟩)).1
        let target := match bdgjsSuccessor T.1 a with
          | some j => (v (rightmostLeafProjection T.1 ⟨j.1, by omega⟩)).1
          | none => R.point
        e i = orbit R.rotation.edge d ∧
          orbit R.rotation.vertex d = source ∧
          orbit R.rotation.vertex (R.rotation.edge d) = target) ∧
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        ∃ d, orbit (facePerm R.rotation) d = f u ∧
          orbit R.rotation.vertex d = (v (rightmostLeafProjection T.1 j)).1) ∧
      (∀ h : 0 < n - 1,
        let i : Fin (n - 1) := ⟨0, h⟩
        let d := src i
        R.rootDart = (if ε then d else R.rotation.edge d) ∧
          orbit R.rotation.edge R.rootDart = e i)

theorem rawMobileGeometry_iso {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    {R S : RawOrientedPointedMap (n - 1)}
    (p : Equiv.Perm (Fin (2 * (n - 1)))) (hα : ∀ d, p (R.rotation.edge d) = S.rotation.edge (p d))
    (hσ : ∀ d, p (R.rotation.vertex d) = S.rotation.vertex (p d))
    (hr : p R.rootDart = S.rootDart) (hp : orbitMap p hσ R.point = S.point)
    (a b : Fin (n - 1) → Fin (2 * (n - 1))) (hs : ∀ i, p (a i) = b i)
    (h : rawMobileGeometry hn T ε R a) : rawMobileGeometry hn T ε S b := by
  let E := orbitEquiv p hα
  let F := orbitEquiv p (facePerm_congr p hα hσ)
  let V := orbitEquiv p hσ
  let W : {w : OrbitClass R.rotation.vertex // w ≠ R.point} ≃
      {w : OrbitClass S.rotation.vertex // w ≠ S.point} := V.subtypeEquiv (fun x => by
        have he : V R.point = S.point := hp
        rw [← he]
        exact V.injective.ne_iff.symm)
  obtain ⟨e, f, v, hface, hdeg, hdist, hedge, hcorner, hroot⟩ := h
  refine ⟨e.trans E, f.trans F, v.trans W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only
    rw [Equiv.trans_apply, hface]
    change orbit (facePerm S.rotation) (p (R.rotation.edge (a _))) = _
    rw [hα, hs]
  · intro u
    have eF : {d // orbit (facePerm R.rotation) d = f u} ≃
        {d // orbit (facePerm S.rotation) d = F (f u)} :=
      p.subtypeEquiv (fun d => F.injective.eq_iff.symm)
    change Nat.card {d // orbit (facePerm S.rotation) d = F (f u)} = 2 * outdegree u.1
    exact (Nat.card_congr eF).symm.trans (hdeg u)
  · intro u
    rw [hdist]
    have he := graphIso_dist (vertexRotationIso p hα hσ) (mapSimpleGraph_connected _)
      (mapSimpleGraph_connected _) (v u).1 R.point
    change (mapSimpleGraph S.rotation).dist (V (v u).1) (V R.point) = _ at he
    rw [show V R.point = S.point from hp] at he
    exact (congrArg Int.ofNat he).symm
  · intro i
    obtain ⟨he, hv, ht⟩ := hedge i
    refine ⟨?_, ?_, ?_⟩
    · rw [Equiv.trans_apply, he]
      change orbit S.rotation.edge (p (a i)) = _
      rw [hs]
    · dsimp only at hv ⊢
      rw [← hs i]
      exact congrArg V hv
    · rw [← hs i, ← hα]
      let j : Fin (T.1.tree.size - 1) := ⟨i.1, by have := T.2.1; omega⟩
      change orbit R.rotation.vertex (R.rotation.edge (a i)) =
        (match bdgjsSuccessor T.1 j with
        | some k => (v (rightmostLeafProjection T.1 ⟨k.1, by omega⟩)).1
        | none => R.point) at ht
      change orbit S.rotation.vertex (p (R.rotation.edge (a i))) =
        (match bdgjsSuccessor T.1 j with
        | some k => (W (v (rightmostLeafProjection T.1 ⟨k.1, by omega⟩))).1
        | none => S.point)
      cases hj : bdgjsSuccessor T.1 j with
      | none =>
        rw [hj] at ht
        exact (congrArg V ht).trans hp
      | some _ =>
        rw [hj] at ht
        exact congrArg V ht
  · intro u
    obtain ⟨d, hf, hv⟩ := hcorner u
    exact ⟨p d, congrArg F hf, congrArg V hv⟩
  · intro hi
    let i : Fin (n - 1) := ⟨0, hi⟩
    obtain ⟨he, ho⟩ := hroot hi
    constructor
    · change S.rootDart = (if ε then b i else S.rotation.edge (b i))
      change R.rootDart = (if ε then a i else R.rotation.edge (a i)) at he
      cases ε
      · change R.rootDart = R.rotation.edge (a i) at he
        change S.rootDart = S.rotation.edge (b i)
        rw [← hr, he, hα, hs]
      · change R.rootDart = a i at he
        change S.rootDart = b i
        rw [← hr, he, hs]
    · rw [← hr]
      exact congrArg E ho

theorem rawRootSource_iso {m : ℕ} {R S : RawOrientedPointedMap m}
    (p : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, p (R.rotation.edge d) = S.rotation.edge (p d))
    (hσ : ∀ d, p (R.rotation.vertex d) = S.rotation.vertex (p d))
    (hr : p R.rootDart = S.rootDart) (hp : orbitMap p hσ R.point = S.point) :
    p (rawRootSource R) = rawRootSource S := by
  have hs : rawRootSign R = rawRootSign S := by
    unfold rawRootSign
    rw [isDescent_congr p hα hσ hp, hr]
  unfold rawRootSource
  rw [← hs]
  cases rawRootSign R <;> simp [hα, hr]

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxCanonicalGeometry.
/-!
# Geometry of the canonical dart numbering

The paired darts give the edge equivalence, and the inserted vertex orbits give the
leaf equivalence. The face data then determine incidence at the prescribed corners.
-/

open BGW.PlaneTree
namespace GrowthFragmentationMartingales.P61.Mobile

theorem pairedOrbit_edge {m : ℕ} (d : Fin (2 * m)) :
    orbit (pairedDartPerm m) (pairedDartPerm m d) = orbit (pairedDartPerm m) d := by
  exact Quotient.sound ((Equiv.Perm.SameCycle.refl (pairedDartPerm m) d).pow_left (n := 1))

def pairedEdgeEquiv (m : ℕ) : Fin m ≃ OrbitClass (pairedDartPerm m) :=
  Equiv.ofBijective (fun i => orbit (pairedDartPerm m) (sourceDart i)) (by
    constructor
    · intro i j h
      obtain ⟨k, hk⟩ := (Quotient.eq.mp h).exists_nat_pow_eq
      have hd (d : Fin (2 * m)) : ((pairedDartPerm m) d).1 / 2 = d.1 / 2 := by
        obtain ⟨a, rfl | rfl⟩ := source_or_target d
        · rw [paired_source]
          change (2 * a.1 + 1) / 2 = (2 * a.1) / 2
          omega
        · rw [paired_target]
          change (2 * a.1) / 2 = (2 * a.1 + 1) / 2
          omega
      have he (k : ℕ) : (((pairedDartPerm m) ^ k) (sourceDart i)).1 / 2 = i.1 := by
        induction k with
        | zero => simp [sourceDart]
        | succ _ ih => rw [pow_succ', Equiv.Perm.mul_apply, hd, ih]
      have hi := he k
      rw [hk] at hi
      exact Fin.ext (by simpa [sourceDart] using hi.symm)
    · intro x
      obtain ⟨d, rfl⟩ := Quotient.exists_rep x
      obtain ⟨i, rfl | rfl⟩ := source_or_target d
      · exact ⟨i, rfl⟩
      · refine ⟨i, ?_⟩
        change orbit (pairedDartPerm m) (sourceDart i) = orbit (pairedDartPerm m) (targetDart i)
        rw [← paired_source i, pairedOrbit_edge])

theorem rawMobileGeometry_forward_of_faces {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool)
    (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm (bdgjsRawMap hn T ε).rotation))
    (hf : ∀ u, let j := T.1.tree.dfsEquiv.symm u.1
      let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
      f u = orbit (facePerm (bdgjsRawMap hn T ε).rotation) (targetDart i))
    (hdeg : ∀ u, Nat.card {d // orbit (facePerm (bdgjsRawMap hn T ε).rotation) d = f u} =
      2 * outdegree u.1) :
    rawMobileGeometry hn T ε (bdgjsRawMap hn T ε) sourceDart := by
  classical
  let R := bdgjsRawMap hn T ε
  let E : OrbitClass R.rotation.vertex ≃ Option (LeafVertex T.1.tree) := insertedOrbitEquiv hn T
  have hnone : E.symm none = R.point := E.symm_apply_eq.mpr (rawForwardPoint_none hn T ε).symm
  let v := (Equiv.optionSubtype R.point) ⟨E.symm, hnone⟩
  let e : Fin (n - 1) ≃ OrbitClass R.rotation.edge := pairedEdgeEquiv (n - 1)
  have hv (u : LeafVertex T.1.tree) : (v u).1 = E.symm (some u) := rfl
  have hEs (d : Fin (2 * (n - 1))) : E (orbit R.rotation.vertex d) = cellDartVertex T d := rfl
  have hsource (i : Fin (n - 1)) : orbit R.rotation.vertex (sourceDart i) =
      (v (rightmostLeafProjection T.1 ⟨i.1, by have := T.2.1; omega⟩)).1 := by
    apply E.injective
    rw [hv, E.apply_symm_apply, hEs, cellDartVertex, cellCorner_source, Option.map_some]
    exact congrArg some (bdgjs_whiteContour_projection T.1 (sourceCorner T.1 (cellSource T i)))
  refine ⟨e, f, v, ?_, hdeg, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only
    rw [show R.rotation.edge (sourceDart _) = targetDart _ from paired_source _]
    exact hf u
  · intro u
    obtain ⟨d, hd⟩ := Quotient.exists_rep (v u).1
    change orbit R.rotation.vertex d = (v u).1 at hd
    have hL : cellDartVertex T d = some u := by rw [← hEs, hd, hv, E.apply_symm_apply]
    rw [← hd]
    change shiftedLabel T.1 u.1 = rawDistance R d
    rw [rawDistance_forward, hL]
    unfold shiftedLabel endpointLabel
    dsimp only
    omega
  · intro i
    refine ⟨rfl, hsource i, ?_⟩
    let a : Fin (T.1.tree.size - 1) := ⟨i.1, by have := T.2.1; omega⟩
    have ha : cellSource T i = a := Fin.ext rfl
    rw [show R.rotation.edge (sourceDart i) = targetDart i from paired_source i]
    apply E.injective
    rw [hEs]
    unfold cellDartVertex
    rw [cellCorner_target, cellSuccessor, ha]
    cases hs : bdgjsSuccessor T.1 a with
    | none =>
      change none = E R.point
      exact (rawForwardPoint_none hn T ε).symm
    | some j =>
      let k := Fin.cast (congrArg (fun d : ℕ => d - 1) T.2.1) j
      have hk : cellSource T k = j := Fin.ext rfl
      change some (whiteContourLeaf T.1 (cellSource T k)) =
        E (v (rightmostLeafProjection T.1 ⟨j.1, by omega⟩)).1
      rw [hv, E.apply_symm_apply, hk]
      exact congrArg some (bdgjs_whiteContour_projection T.1 (sourceCorner T.1 j))
  · intro u
    let j := T.1.tree.dfsEquiv.symm u.1
    let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
    have hj := internalSource_bound T.1 u
    have hi : i.1 = j.1 := by
      change j.1 % (n - 1) = j.1
      apply Nat.mod_eq_of_lt
      have hs := T.2.1
      omega
    let q := facePerm R.rotation
    let d := sourceDart i
    have he : q (targetDart i) = R.rotation.vertex d := by
      change R.rotation.vertex (pairedDartPerm (n - 1) (targetDart i)) = _
      rw [paired_target]
    refine ⟨R.rotation.vertex d, ?_, ?_⟩
    · rw [← he, hf u]
      exact Quotient.sound ((Equiv.Perm.SameCycle.refl q (targetDart i)).pow_left (n := 1))
    · have hV : orbit R.rotation.vertex (R.rotation.vertex d) = orbit R.rotation.vertex d :=
        Quotient.sound ((Equiv.Perm.SameCycle.refl R.rotation.vertex d).pow_left (n := 1))
      rw [hV]
      exact (hsource i).trans (congrArg (fun k => (v (rightmostLeafProjection T.1 k)).1)
        (Fin.ext hi))
  · intro h
    let i : Fin (n - 1) := ⟨0, h⟩
    change R.rootDart = (if ε then sourceDart i else R.rotation.edge (sourceDart i)) ∧ _
    cases ε
    · refine ⟨(paired_source i).symm, ?_⟩
      change orbit (pairedDartPerm (n - 1)) (targetDart i) = _
      exact (congrArg (orbit _) (paired_source i).symm).trans (pairedOrbit_edge _)
    · exact ⟨rfl, rfl⟩

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxInverseIncidence.
/-!
# Connectivity of the inverse incidences

The backward walk around a face climbs until it reaches an ascending dart. Working
from the largest distance downward shows that the incidence component is constant
around each original map vertex, and then across the whole map.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem rotation_first_positive {D : Type*} [Finite D] (p : Equiv.Perm D)
    (d : D) (P : D → Prop) (hd : P d) :
    ∃ k : ℕ, 0 < k ∧ P ((p ^ k) d) ∧ ∀ j : ℕ, 0 < j → j < k → ¬ P ((p ^ j) d) := by
  classical
  let hex : ∃ k : ℕ, 0 < k ∧ P ((p ^ k) d) :=
    ⟨orderOf p, orderOf_pos p, by simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj h hP => Nat.find_min hex h ⟨hj, hP⟩⟩

theorem rawDistance_symm_vertex {m : ℕ} (R : RawOrientedPointedMap m)
    (d : Fin (2 * m)) : rawDistance R (R.rotation.vertex.symm d) = rawDistance R d := by
  have horbit : orbit R.rotation.vertex (R.rotation.vertex.symm d) = orbit R.rotation.vertex d :=
    Quotient.sound ((Equiv.Perm.SameCycle.refl R.rotation.vertex d).symm_apply_left)
  unfold rawDistance
  rw [horbit]

theorem isDescent_edge {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    isDescent R (R.rotation.edge d) = !isDescent R d := by
  obtain h | h := mapDistance_step R d
  · have hd : isDescent R d = true := decide_eq_true h
    have he : isDescent R (R.rotation.edge d) = false := by
      unfold isDescent
      rw [R.rotation.edge_involutive]
      exact decide_eq_false (by omega)
    rw [hd, he]
    rfl
  · have hd : isDescent R d = false := decide_eq_false (by omega)
    have he : isDescent R (R.rotation.edge d) = true := by
      unfold isDescent
      rw [R.rotation.edge_involutive]
      exact decide_eq_true h
    rw [hd, he]
    rfl

theorem faceSymm_eq {m : ℕ} (R : BDGJSRotationSystem m) (d : Fin (2 * m)) :
    (facePerm R).symm d = R.edge (R.vertex.symm d) := by
  apply (facePerm R).injective
  rw [Equiv.apply_symm_apply]
  change d = R.vertex (R.edge (R.edge (R.vertex.symm d)))
  rw [R.edge_involutive, Equiv.apply_symm_apply]

theorem rawDistance_faceSymm_of_descent {m : ℕ} (R : RawOrientedPointedMap m)
    (d : Fin (2 * m)) (h : isDescent R ((facePerm R.rotation).symm d) = true) :
    rawDistance R ((facePerm R.rotation).symm d) = rawDistance R d + 1 := by
  have h' : rawDistance R ((facePerm R.rotation).symm d) =
      rawDistance R (R.rotation.edge ((facePerm R.rotation).symm d)) + 1 := of_decide_eq_true h
  rw [faceSymm_eq, R.rotation.edge_involutive, rawDistance_symm_vertex] at h'
  simpa only [faceSymm_eq] using h'

theorem inverseIncidence_rotational_invariant {m : ℕ} (R : RawOrientedPointedMap m)
    {X : Type*} (c : Fin (2 * m) → X) (he : ∀ d, c (R.rotation.edge d) = c d)
    (hv : ∀ a b, isDescent R a = true → isDescent R b = true →
      R.rotation.vertex.SameCycle a b → c a = c b)
    (hf : ∀ a b, isDescent R a = false → isDescent R b = false →
      (facePerm R.rotation).SameCycle a b → c a = c b) :
    ∀ d, c (R.rotation.vertex.symm d) = c d := by
  classical
  let s := R.rotation.vertex
  let q := facePerm R.rotation
  let z : Fin (2 * m) → ℕ := fun d => (mapSimpleGraph R.rotation).dist
    (orbit R.rotation.vertex d) R.point
  let M := Finset.univ.sup z
  have hz (d : Fin (2 * m)) : (z d : ℤ) = rawDistance R d := rfl
  have hM (d : Fin (2 * m)) : z d ≤ M := Finset.le_sup (Finset.mem_univ d)
  have hstep (d : Fin (2 * m)) (hd : isDescent R (q.symm d) = true) : z (q.symm d) = z d + 1 := by
    have hh : (z (q.symm d) : ℤ) = (z d : ℤ) + 1 :=
      rawDistance_faceSymm_of_descent R d hd
    exact_mod_cast hh
  have hdv (d : Fin (2 * m)) : z (s.symm d) = z d := by
    have h := rawDistance_symm_vertex R d
    rw [← hz, ← hz] at h
    exact_mod_cast h
  suffices hall : ∀ k d, M - z d = k → c (s.symm d) = c d by
    intro d
    exact hall _ d rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have htarget (a : Fin (2 * m)) (ha : M - z a = k) (hd : isDescent R a = false) :
        c (s.symm a) = c a := by
      obtain ⟨r, hr, hlast, hprior⟩ := rotation_first_positive q.symm a
        (fun b => isDescent R b = false) hd
      have hdesc (j : ℕ) (hj : 0 < j) (hjr : j < r) : isDescent R ((q.symm ^ j) a) = true := by
        cases heq : isDescent R ((q.symm ^ j) a) with
        | false => exact (hprior j hj hjr heq).elim
        | true => rfl
      have hclimb (j : ℕ) (hj : j < r) : z ((q.symm ^ j) a) = z a + j := by
        induction j with
        | zero => simp
        | succ j hin =>
          have h := hstep ((q.symm ^ j) a) (by
            rw [← Equiv.Perm.mul_apply, ← pow_succ']
            exact hdesc _ (Nat.succ_pos _) hj)
          rw [pow_succ', Equiv.Perm.mul_apply, h, hin (by omega)]
          omega
      have hcolor (j : ℕ) (hj : j < r) : c ((q.symm ^ (j + 1)) a) = c (q.symm a) := by
        induction j with
        | zero => rw [Nat.zero_add, pow_one]
        | succ j hin =>
          let b := (q.symm ^ (j + 1)) a
          have hb : z b = z a + (j + 1) := hclimb _ hj
          have hbM := hM b
          have hlt : M - z b < k := by omega
          rw [pow_succ', Equiv.Perm.mul_apply, faceSymm_eq, he, ih _ hlt b rfl, hin (by omega)]
      have hcyc : q.SameCycle a ((q.symm ^ r) a) := by
        apply Equiv.Perm.SameCycle.of_inv
        exact (Equiv.Perm.SameCycle.refl q.symm a).pow_right (n := r)
      have hfinal := (hcolor (r - 1) (by omega))
      rw [show r - 1 + 1 = r by omega] at hfinal
      calc
        c (s.symm a) = c (q.symm a) := by
          rw [show q.symm a = R.rotation.edge (s.symm a) from faceSymm_eq _ _]
          exact (he _).symm
        _ = c ((q.symm ^ r) a) := hfinal.symm
        _ = c a := (hf a _ hd hlast hcyc).symm
    intro d hd
    cases hD : isDescent R d with
    | false => exact htarget d hd hD
    | true =>
      obtain ⟨r, hr, hlast, hprior⟩ := rotation_first_positive s.symm d
        (fun a => isDescent R a = true) hD
      have hdist (j : ℕ) : z ((s.symm ^ j) d) = z d := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hdv, ih]
      have hcolor (j : ℕ) (hj : j < r) : c ((s.symm ^ (j + 1)) d) = c (s.symm d) := by
        induction j with
        | zero => rw [Nat.zero_add, pow_one]
        | succ j hin =>
          let a := (s.symm ^ (j + 1)) d
          have ha : M - z a = k := by rw [show z a = z d from hdist (j + 1), hd]
          have has : isDescent R a = false := Bool.eq_false_iff.mpr (hprior _ (by omega) hj)
          rw [pow_succ', Equiv.Perm.mul_apply, htarget a ha has, hin (by omega)]
      have hcyc : s.SameCycle d ((s.symm ^ r) d) := by
        apply Equiv.Perm.SameCycle.of_inv
        exact (Equiv.Perm.SameCycle.refl s.symm d).pow_right (n := r)
      have hfinal := hcolor (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at hfinal
      exact hfinal.symm.trans (hv d _ hD hlast hcyc).symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxDartCycles.
/-!
# Enumerating a dart orbit

The bounded walk in `dartCycle` lists the orbit without repetition, starting at its seed.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem dartCycle_period {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) :
    ∃ r : ℕ, 0 < r ∧ (p ^ r) d = d ∧
      (∀ j : ℕ, 0 < j → j < r → (p ^ j) d ≠ d) ∧
      dartCycle p d = (List.range r).map (fun i => (p ^ i) d) := by
  obtain ⟨r, hr, hret, hmin⟩ := rotation_first_positive p d (· = d) rfl
  have hin (i j : ℕ) (hi : i < r) (hj : j < r) (he : (p ^ i) d = (p ^ j) d) : i = j := by
    wlog hij : i ≤ j generalizing i j
    · exact (this j i hj hi he.symm (by omega)).symm
    by_contra! hne
    have hpow : (p ^ j) d = (p ^ i) ((p ^ (j - i)) d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
    rw [hpow] at he
    exact hmin (j - i) (by omega) (by omega) ((p ^ i).injective he).symm
  have hrD : r ≤ D := by
    have h := Fintype.card_le_of_injective (fun i : Fin r => (p ^ i.1) d)
      (fun i j h => Fin.ext (hin i.1 j.1 i.2 j.2 h))
    simpa only [Fintype.card_fin] using h
  let f (i : ℕ) := (p ^ (i + 1)) d
  let l := (List.range (D - 1)).map f
  let keep (x : Fin D) := x != d
  have hlen : l.length = D - 1 := by simp [l]
  have hget (i : ℕ) (hi : i < l.length) : l[i] = (p ^ (i + 1)) d := by
    simp only [l, List.getElem_map, List.getElem_range, f]
  have hbefore (i : ℕ) (hi : i < l.length) (hir : i < r - 1) : (!keep l[i]) = false := by
    have he : keep l[i] = true := by
      unfold keep
      rw [hget]
      exact bne_iff_ne.mpr (hmin _ (by omega) (by omega))
    rw [he]
    rfl
  have hfind : l.findIdx (fun x => !keep x) = r - 1 := by
    rcases eq_or_lt_of_le hrD with he | hlt
    · rw [he, ← hlen]
      apply List.findIdx_eq_length_of_false
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact hbefore i hi (by omega)
    · have hb : r - 1 < l.length := by omega
      apply (List.findIdx_eq hb).mpr
      refine ⟨?_, fun i hi => hbefore i _ hi⟩
      have he : l[r - 1] = d := by
        rw [hget, show r - 1 + 1 = r by omega, hret]
      rw [he]
      simp [keep]
  have hc : dartCycle p d = (List.range r).map (fun i => (p ^ i) d) := by
    unfold dartCycle
    simp only [p.iterate_eq_pow]
    change d :: l.takeWhile keep = _
    rw [List.takeWhile_eq_take_findIdx_not, hfind]
    have hre : r - 1 + 1 = r := by omega
    conv_rhs => rw [← hre, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [← List.map_take, List.take_range, min_eq_left (by omega : r - 1 ≤ D - 1)]
    simp [f, Function.comp_def]
  exact ⟨r, hr, hret, hmin, hc⟩

theorem dartCycle_nodup_mem {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) :
    (dartCycle p d).Nodup ∧ ∀ e, e ∈ dartCycle p d ↔ p.SameCycle d e := by
  obtain ⟨r, hr, hret, hmin, hc⟩ := dartCycle_period p d
  have hin (i j : ℕ) (hi : i < r) (hj : j < r) (he : (p ^ i) d = (p ^ j) d) : i = j := by
    wlog hij : i ≤ j generalizing i j
    · exact (this j i hj hi he.symm (by omega)).symm
    by_contra! hne
    have hpow : (p ^ j) d = (p ^ i) ((p ^ (j - i)) d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
    rw [hpow] at he
    exact hmin (j - i) (by omega) (by omega) ((p ^ i).injective he).symm
  have hpow (k : ℕ) : ∃ j < r, (p ^ j) d = (p ^ k) d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < r
      · exact ⟨k, hk, rfl⟩
      · have hrk : r ≤ k := le_of_not_gt hk
        obtain ⟨j, hj, he⟩ := ih (k - r) (by omega)
        refine ⟨j, hj, he.trans ?_⟩
        conv_rhs => rw [← Nat.sub_add_cancel hrk, pow_add, Equiv.Perm.mul_apply, hret]
  rw [hc]
  constructor
  · rw [List.nodup_iff_injective_getElem]
    intro i j he
    have hi : i.1 < r := by simpa only [List.length_map, List.length_range] using i.2
    have hj : j.1 < r := by simpa only [List.length_map, List.length_range] using j.2
    apply Fin.ext
    simp only [List.getElem_map, List.getElem_range] at he
    exact hin i.1 j.1 hi hj he
  · intro e
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (Equiv.Perm.SameCycle.refl p d).pow_right (n := i)
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      obtain ⟨j, hj, he⟩ := hpow i
      exact ⟨j, hj, he.trans hi⟩

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxInverseTree.
/-!
# The inverse incidence tree of a planar rotation system

Descending darts supply the edges between non-point vertices and faces. Connectivity
and the Euler equality give a tree, with one distinct incidence edge for each descent.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

abbrev DescendingDart {m : ℕ} (R : RawOrientedPointedMap m) :=
  {d : Fin (2 * m) // isDescent R d = true}

abbrev NonpointVertex {m : ℕ} (R : RawOrientedPointedMap m) :=
  {v : OrbitClass R.rotation.vertex // v ≠ R.point}

def inverseIncidenceWhite {m : ℕ} (R : RawOrientedPointedMap m)
    (d : DescendingDart R) : NonpointVertex R :=
  ⟨orbit R.rotation.vertex d.1, by
    intro h
    have hz := (of_decide_eq_true d.2 : rawDistance R d.1 =
      rawDistance R (R.rotation.edge d.1) + 1)
    have hzero : rawDistance R d.1 = 0 := by simp [rawDistance, h]
    have hpos : 0 ≤ rawDistance R (R.rotation.edge d.1) := by unfold rawDistance; positivity
    omega⟩

def inverseIncidenceBlack {m : ℕ} (R : RawOrientedPointedMap m)
    (d : DescendingDart R) : OrbitClass (facePerm R.rotation) :=
  orbit (facePerm R.rotation) (R.rotation.edge d.1)

theorem inverseIncidenceWhite_surjective {m : ℕ} (R : RawOrientedPointedMap m) :
    Function.Surjective (inverseIncidenceWhite R) := by
  rintro ⟨v, hv⟩
  let G := mapSimpleGraph R.rotation
  have hC : G.Connected := mapSimpleGraph_connected R.rotation
  obtain ⟨p, hp⟩ := hC.exists_walk_length_eq_dist v R.point
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ u _ h p =>
    have h₁ := G.dist_le p
    have h₂ : G.dist v R.point ≤ G.dist v u + G.dist u R.point := hC.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h₂
    rw [SimpleGraph.Walk.length_cons] at hp
    have hdist : G.dist v R.point = G.dist u R.point + 1 := by omega
    obtain ⟨d, hd, he⟩ := h
    refine ⟨⟨d, ?_⟩, Subtype.ext hd⟩
    apply decide_eq_true
    change (G.dist (orbit R.rotation.vertex d) R.point : ℤ) =
      (G.dist (orbit R.rotation.vertex (R.rotation.edge d)) R.point : ℤ) + 1
    rw [hd, he]
    exact_mod_cast hdist

theorem rawDistance_vertex {m : ℕ} (R : RawOrientedPointedMap m)
    (d : Fin (2 * m)) : rawDistance R (R.rotation.vertex d) = rawDistance R d := by
  have h := rawDistance_symm_vertex R (R.rotation.vertex d)
  rwa [Equiv.symm_apply_apply, eq_comm] at h

theorem inverseIncidenceBlack_surjective {m : ℕ} (R : RawOrientedPointedMap m) :
    Function.Surjective (inverseIncidenceBlack R) := by
  intro f
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  let q := facePerm R.rotation
  have hface (k : ℕ) : orbit q ((q ^ k) d) = f :=
    (Quotient.sound ((Equiv.Perm.SameCycle.refl q d).pow_left (n := k))).trans hd
  by_contra h
  have hd' (k : ℕ) : isDescent R ((q ^ k) d) = true := by
    let e := (q ^ k) d
    cases hf : isDescent R e with
    | true => rfl
    | false =>
      exfalso
      have he : isDescent R (R.rotation.edge e) = true := by
        rw [isDescent_edge, hf]
        rfl
      apply h
      refine ⟨⟨R.rotation.edge e, he⟩, ?_⟩
      change orbit q (R.rotation.edge (R.rotation.edge e)) = f
      rw [R.rotation.edge_involutive]
      exact hface k
  have hwalk (k : ℕ) : rawDistance R ((q ^ k) d) = rawDistance R d - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdec : rawDistance R ((q ^ k) d) = rawDistance R (R.rotation.edge ((q ^ k) d)) + 1 :=
        of_decide_eq_true (hd' k)
      rw [pow_succ', Equiv.Perm.mul_apply]
      change rawDistance R (R.rotation.vertex (R.rotation.edge ((q ^ k) d))) = _
      rw [rawDistance_vertex]
      omega
  have hfin := hwalk (orderOf q)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hfin
  have hpos := orderOf_pos q
  omega

def descentOf {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : DescendingDart R :=
  if hd : isDescent R d = true then ⟨d, hd⟩ else
    ⟨R.rotation.edge d, by
      rw [isDescent_edge, Bool.eq_false_iff.mpr hd]
      rfl⟩

theorem descentOf_edge {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    descentOf R (R.rotation.edge d) = descentOf R d := by
  apply Subtype.ext
  cases hd : isDescent R d <;> simp [descentOf, isDescent_edge, hd, R.rotation.edge_involutive]

theorem inverseIncidenceGraph_connected {m : ℕ} (R : RawOrientedPointedMap m) :
    (indexedIncidenceGraph (inverseIncidenceWhite R) (inverseIncidenceBlack R)).Connected := by
  let w := inverseIncidenceWhite R
  let b := inverseIncidenceBlack R
  let G := indexedIncidenceGraph w b
  let L (d : DescendingDart R) := G.connectedComponentMk (Sum.inl (w d))
  let B (d : DescendingDart R) := G.connectedComponentMk (Sum.inr (b d))
  have hLB (d : DescendingDart R) : L d = B d :=
    SimpleGraph.ConnectedComponent.sound (indexedIncidenceGraph_adj w b d).reachable
  let c (d : Fin (2 * m)) := L (descentOf R d)
  have hα (d : Fin (2 * m)) : c (R.rotation.edge d) = c d := congrArg L (descentOf_edge R d)
  have hσinv := inverseIncidence_rotational_invariant R c hα (by
    intro a d ha hd h
    unfold c descentOf
    rw [dite_eq_left ha, dite_eq_left hd]
    exact congrArg (fun v => G.connectedComponentMk (Sum.inl v))
      (Subtype.ext (Quotient.sound h))) (by
    intro a d ha hd h
    change L (descentOf R a) = L (descentOf R d)
    rw [hLB, hLB]
    apply congrArg (fun f => G.connectedComponentMk (Sum.inr f))
    change orbit (facePerm R.rotation) (R.rotation.edge (descentOf R a).1) =
      orbit (facePerm R.rotation) (R.rotation.edge (descentOf R d).1)
    rw [descentOf, descentOf, dite_eq_right (by simp [ha]), dite_eq_right (by simp [hd]),
      R.rotation.edge_involutive, R.rotation.edge_involutive]
    exact Quotient.sound h)
  have hσ (d : Fin (2 * m)) : c (R.rotation.vertex d) = c d := by
    have h := hσinv (R.rotation.vertex d)
    rwa [Equiv.symm_apply_apply, eq_comm] at h
  have hαinv (d : Fin (2 * m)) : c (R.rotation.edge.symm d) = c d := by
    have h := hα (R.rotation.edge.symm d)
    rwa [Equiv.apply_symm_apply, eq_comm] at h
  have hconst (a d : Fin (2 * m)) : c a = c d := by
    obtain ⟨l, hl, he⟩ := R.rotation.connected a d
    rw [← he]
    clear he
    induction l generalizing a with
    | nil => rfl
    | cons g l ih =>
      have hs : c (g a) = c a := by
        rcases hl g List.mem_cons_self with rfl | rfl | rfl | rfl
        · exact hα a
        · exact hαinv a
        · exact hσ a
        · exact hσinv a
      exact hs.symm.trans (ih (g a) (fun h hm => hl h (List.mem_cons_of_mem _ hm)))
  have hc (a d : DescendingDart R) : L a = L d := by
    have h := hconst a.1 d.1
    change L (descentOf R a.1) = L (descentOf R d.1) at h
    rwa [descentOf, descentOf, dite_eq_left a.2, dite_eq_left d.2] at h
  let a : DescendingDart R := ⟨rawRootSource R, rawRootSource_isDescent R⟩
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl (w a), ?_⟩
  rintro (v | f)
  · obtain ⟨d, rfl⟩ := inverseIncidenceWhite_surjective R v
    exact SimpleGraph.ConnectedComponent.exact (hc a d)
  · obtain ⟨d, rfl⟩ := inverseIncidenceBlack_surjective R f
    exact SimpleGraph.ConnectedComponent.exact ((hc a d).trans (hLB d))

theorem card_descendingDart {m : ℕ} (R : RawOrientedPointedMap m) :
    Nat.card (DescendingDart R) = m := by
  let f : DescendingDart R ⊕ DescendingDart R → Fin (2 * m) :=
    Sum.elim Subtype.val (fun d => R.rotation.edge d.1)
  have h : Function.Bijective f := by
    constructor
    · rintro (a | a) (d | d) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · have h := congrArg (isDescent R) he
        change isDescent R a.1 = isDescent R (R.rotation.edge d.1) at h
        rw [a.2, isDescent_edge, d.2] at h
        contradiction
      · have h := congrArg (isDescent R) he
        change isDescent R (R.rotation.edge a.1) = isDescent R d.1 at h
        rw [isDescent_edge, a.2, d.2] at h
        contradiction
      · exact congrArg Sum.inr (Subtype.ext (R.rotation.edge.injective he))
    · intro d
      cases hd : isDescent R d with
      | true => exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩
      | false =>
        have hp : isDescent R (R.rotation.edge d) = true := by
          rw [isDescent_edge, hd]
          rfl
        exact ⟨Sum.inr ⟨R.rotation.edge d, hp⟩, R.rotation.edge_involutive d⟩
  have hc := Nat.card_congr (Equiv.ofBijective f h)
  rw [Nat.card_sum, Nat.card_fin] at hc
  omega

theorem card_inverseVertex {m : ℕ} (R : RawOrientedPointedMap m) :
    Nat.card (NonpointVertex R ⊕ OrbitClass (facePerm R.rotation)) = m + 1 := by
  classical
  have hv : Nat.card (NonpointVertex R) + 1 = Nat.card (OrbitClass R.rotation.vertex) := by
    rw [← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe R.point)
  rw [Nat.card_sum]
  have he := R.rotation.genus_zero
  change Nat.card (OrbitClass R.rotation.vertex) + Nat.card (OrbitClass (facePerm R.rotation)) =
    m + 2 at he
  omega

theorem inverseIncidenceGraph_isTree {m : ℕ} (R : RawOrientedPointedMap m) :
    (indexedIncidenceGraph (inverseIncidenceWhite R) (inverseIncidenceBlack R)).IsTree := by
  classical
  let w := inverseIncidenceWhite R
  let b := inverseIncidenceBlack R
  let G := indexedIncidenceGraph w b
  have hconn : G.Connected := inverseIncidenceGraph_connected R
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hE : Nat.card G.edgeSet ≤ m := by
    exact (Nat.card_le_card_of_surjective _ (indexedIncidenceEdge_surjective w b)).trans
      (card_descendingDart R).le
  have hV := card_inverseVertex R
  have hEq : Nat.card G.edgeSet + 1 =
      Nat.card (NonpointVertex R ⊕ OrbitClass (facePerm R.rotation)) := by omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hEq⟩

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxTreeTraversal.
/-!
# Ordered traversal of the inverse incidence tree

The lists of darts at the white and black ends enumerate the adjacent incidences. In a tree,
forbidding the incoming edge makes the unfolded paths from an incidence vertex unique.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.PlaneTree

abbrev InverseVertex {m : ℕ} (R : RawOrientedPointedMap m) :=
  NonpointVertex R ⊕ OrbitClass (facePerm R.rotation)

abbrev inverseGraph {m : ℕ} (R : RawOrientedPointedMap m) : SimpleGraph (InverseVertex R) :=
  indexedIncidenceGraph (inverseIncidenceWhite R) (inverseIncidenceBlack R)

def inverseEnd {m : ℕ} (R : RawOrientedPointedMap m) (white : Bool) (d : Fin (2 * m)) :
    InverseVertex R :=
  if white then Sum.inl (inverseIncidenceWhite R (descentOf R d))
  else Sum.inr (inverseIncidenceBlack R (descentOf R d))

theorem rawMobileChildren_spec {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    (rawMobileChildren R root white d).Nodup ∧
    ∀ e, e ∈ rawMobileChildren R root white d ↔
      isDescent R e = true ∧ inverseEnd R white e = inverseEnd R white d ∧
        (root = true ∨ e ≠ d) := by
  let A := R.rotation.edge
  let q := facePerm R.rotation
  let l := if white then dartCycle R.rotation.vertex d else (dartCycle q.symm (A d)).map A
  have hn : l.Nodup := by
    cases white
    · exact (dartCycle_nodup_mem q.symm (A d)).1.map A.injective
    · exact (dartCycle_nodup_mem R.rotation.vertex d).1
  have hl : l.head? = some d := by
    cases white
    · change ((dartCycle q.symm (A d)).map A).head? = some d
      simp [dartCycle, A, R.rotation.edge_involutive]
    · rfl
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hl
  let L := l.filter (isDescent R)
  have hL : L = d :: t.filter (isDescent R) := by
    rw [show L = l.filter (isDescent R) from rfl, ht, List.filter_cons_of_pos hd]
  have hnd := hn.filter (isDescent R)
  change L.Nodup at hnd
  have hmem (e : Fin (2 * m)) : e ∈ L ↔ isDescent R e = true ∧
      inverseEnd R white e = inverseEnd R white d := by
    refine ⟨?_, ?_⟩
    · intro he
      obtain ⟨hem, hes⟩ := List.mem_filter.mp he
      refine ⟨hes, ?_⟩
      cases white
      · change e ∈ (dartCycle q.symm (A d)).map A at hem
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hem
        have horb := (dartCycle_nodup_mem q.symm (A d)).2 a |>.mp ha
        unfold inverseEnd
        simp only [Bool.false_eq_true, ite_false, descentOf, dite_eq_left hd, dite_eq_left hes]
        apply congrArg Sum.inr
        change orbit q (A (A a)) = orbit q (A d)
        rw [R.rotation.edge_involutive]
        exact Quotient.sound horb.of_inv.symm
      · have horb := (dartCycle_nodup_mem R.rotation.vertex d).2 e |>.mp hem
        unfold inverseEnd
        simp only [ite_true, descentOf, dite_eq_left hd, dite_eq_left hes]
        exact congrArg Sum.inl (Subtype.ext (Quotient.sound horb.symm))
    · rintro ⟨he, heq⟩
      apply List.mem_filter.mpr
      refine ⟨?_, he⟩
      cases white
      · change e ∈ (dartCycle q.symm (A d)).map A
        refine List.mem_map.mpr ⟨A e, ?_, R.rotation.edge_involutive e⟩
        unfold inverseEnd at heq
        simp only [Bool.false_eq_true, ite_false, descentOf, dite_eq_left hd, dite_eq_left he,
          Sum.inr.injEq] at heq
        exact (dartCycle_nodup_mem q.symm (A d)).2 (A e) |>.mpr ((Quotient.eq.mp heq).symm.inv)
      · unfold inverseEnd at heq
        simp only [ite_true, descentOf, dite_eq_left hd, dite_eq_left he, Sum.inl.injEq] at heq
        exact (dartCycle_nodup_mem R.rotation.vertex d).2 e |>.mpr
          ((Quotient.eq.mp (congrArg Subtype.val heq)).symm)
  have hRaw : rawMobileChildren R root white d = if root then L else L.drop 1 := by
    cases root <;> cases white <;> rfl
  rw [hRaw]
  cases root
  · change (L.drop 1).Nodup ∧ _
    refine ⟨hnd.drop, fun e => ?_⟩
    change e ∈ L.drop 1 ↔ _
    rw [hL, List.drop_succ_cons, List.drop_zero]
    have hAvoid : d ∉ t.filter (isDescent R) := by
      rw [hL] at hnd
      exact hnd.notMem
    have hmain : e ∈ t.filter (isDescent R) ↔ e ∈ L ∧ e ≠ d := by
      rw [hL, List.mem_cons]
      constructor
      · intro he
        exact ⟨Or.inr he, fun eq => hAvoid (eq ▸ he)⟩
      · rintro ⟨rfl | he, hne⟩
        · exact (hne rfl).elim
        · exact he
    rw [hmain, hmem]
    simp only [Bool.false_eq_true, false_or, and_assoc]
  · change L.Nodup ∧ _
    refine ⟨hnd, fun e => ?_⟩
    change e ∈ L ↔ _
    rw [hmem]
    simp

def inverseTraversalVertices {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List (InverseVertex R)
  | 0, _, white, d => [inverseEnd R white d]
  | fuel + 1, root, white, d => inverseEnd R white d ::
      (rawMobileChildren R root white d).flatMap (inverseTraversalVertices R fuel false (!white))

theorem inverseTraversal_length {m : ℕ} (R : RawOrientedPointedMap m)
    (fuel : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseTraversalVertices R fuel root white d).length =
      (rawMobileDataAux R fuel root white d).tree.size := by
  induction fuel generalizing root white d with
  | zero => simp [inverseTraversalVertices, rawMobileDataAux]
  | succ k ih =>
    simp only [inverseTraversalVertices, rawMobileDataAux, List.length_cons, List.length_flatMap,
      size_node, List.map_map, Function.comp_def]
    simp only [ih, Nat.add_comm]

theorem inverseEnd_adj {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (d : Fin (2 * m)) :
    (inverseGraph R).Adj (inverseEnd R white d) (inverseEnd R (!white) d) := by
  have h := indexedIncidenceGraph_adj (inverseIncidenceWhite R) (inverseIncidenceBlack R)
    (descentOf R d)
  cases white
  · exact h.symm
  · exact h

theorem inverseEnd_adj_index {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (d : Fin (2 * m)) (v : InverseVertex R)
    (h : (inverseGraph R).Adj (inverseEnd R white d) v) :
    ∃ e, isDescent R e = true ∧ inverseEnd R white e = inverseEnd R white d ∧
      inverseEnd R (!white) e = v := by
  obtain ⟨e, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h <;> cases white
  · cases ha
  · exact ⟨e.1, e.2, by simpa [inverseEnd, descentOf, e.2] using ha.symm,
      by simpa [inverseEnd, descentOf, e.2] using hb.symm⟩
  · exact ⟨e.1, e.2, by simpa [inverseEnd, descentOf, e.2] using hb.symm,
      by simpa [inverseEnd, descentOf, e.2] using ha.symm⟩
  · cases hb

theorem inverseEnd_eq_both {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) {d e : Fin (2 * m)} (hd : isDescent R d = true) (he : isDescent R e = true)
    (h₁ : inverseEnd R white d = inverseEnd R white e)
    (h₂ : inverseEnd R (!white) d = inverseEnd R (!white) e) : d = e := by
  let f := indexedIncidenceEdge (inverseIncidenceWhite R) (inverseIncidenceBlack R)
  have hf : Function.Surjective f := indexedIncidenceEdge_surjective _ _
  have ht := inverseIncidenceGraph_isTree R
  have hcard : Nat.card (inverseGraph R).edgeSet = m := by
    have h : Nat.card (inverseGraph R).edgeSet + 1 = Nat.card (InverseVertex R) :=
      (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    have hv : Nat.card (InverseVertex R) = m + 1 := card_inverseVertex R
    omega
  let E : DescendingDart R ≃ (inverseGraph R).edgeSet :=
    (Finite.equivFinOfCardEq (card_descendingDart R)).trans (Finite.equivFinOfCardEq hcard).symm
  have hin : Function.Injective f := by
    have hs : Function.Surjective (E.symm ∘ f) := E.symm.surjective.comp hf
    exact fun _ _ h => (Finite.injective_iff_surjective.mpr hs) (congrArg E.symm h)
  have eq_w : inverseIncidenceWhite R ⟨d, hd⟩ = inverseIncidenceWhite R ⟨e, he⟩ := by
    cases white <;> simp_all only [inverseEnd, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ite_false, ite_true, descentOf, dite_eq_left, Sum.inl.injEq, Sum.inr.injEq]
  have eq_b : inverseIncidenceBlack R ⟨d, hd⟩ = inverseIncidenceBlack R ⟨e, he⟩ := by
    cases white <;> simp_all only [inverseEnd, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ite_false, ite_true, descentOf, dite_eq_left, Sum.inr.injEq]
  have hfe : f ⟨d, hd⟩ = f ⟨e, he⟩ := by
    apply Subtype.ext
    change s(Sum.inl _, Sum.inr _) = s(Sum.inl _, Sum.inr _)
    rw [eq_w, eq_b]
  exact congrArg Subtype.val (hin hfe)

theorem inverseTraversal_spec {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    (inverseTraversalVertices R k root white d).Nodup ∧
      ∀ v, v ∈ inverseTraversalVertices R k root white d ↔
        ∃ p : (inverseGraph R).Walk (inverseEnd R white d) v,
          p.length ≤ k ∧ p.IsPath ∧ (root = true ∨ inverseEnd R (!white) d ∉ p.support) := by
  let G := inverseGraph R
  have ht := (inverseIncidenceGraph_isTree R).isAcyclic
  have hnil (root white : Bool) (d : Fin (2 * m)) :
      ∃ p : G.Walk (inverseEnd R white d) (inverseEnd R white d),
        p.length = 0 ∧ p.IsPath ∧ (root = true ∨ inverseEnd R (!white) d ∉ p.support) := by
    refine ⟨SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil, Or.inr ?_⟩
    simpa using (inverseEnd_adj R white d).ne.symm
  induction k generalizing root white d with
  | zero =>
    refine ⟨List.nodup_singleton _, fun v => ?_⟩
    change v ∈ [inverseEnd R white d] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton] at h
      subst v
      obtain ⟨p, h, hp, hv⟩ := hnil root white d
      exact ⟨p, h.le, hp, hv⟩
    · rintro ⟨p, hp, _, _⟩
      cases p with
      | nil => exact List.mem_singleton_self _
      | cons _ p => simp only [SimpleGraph.Walk.length_cons] at hp; omega
  | succ k ih =>
    let u := inverseEnd R white d
    let children := rawMobileChildren R root white d
    have hchildren := rawMobileChildren_spec R root white d hd
    have hchild (e : Fin (2 * m)) (he : e ∈ children) := (hchildren.2 e).mp he
    have hAdj (e : Fin (2 * m)) (he : e ∈ children) : G.Adj u (inverseEnd R (!white) e) := by
      change G.Adj (inverseEnd R white d) _
      rw [← (hchild e he).2.1]
      exact inverseEnd_adj R white e
    have hpath (e : Fin (2 * m)) (he : e ∈ children) (v : InverseVertex R)
        (hv : v ∈ inverseTraversalVertices R k false (!white) e) :
        ∃ p : G.Walk u v, p.length ≤ k + 1 ∧ p.IsPath ∧
          (root = true ∨ inverseEnd R (!white) d ∉ p.support) ∧
          p.snd = inverseEnd R (!white) e := by
      obtain ⟨p, hlen, hp, havoid⟩ := (ih false (!white) e (hchild e he).1).2 v |>.mp hv
      have hu : u ∉ p.support := by
        rcases havoid with h | h
        · contradiction
        · simpa only [Bool.not_not, (hchild e he).2.1] using h
      let q := p.cons (hAdj e he)
      have hq : q.IsPath := hp.cons hu
      refine ⟨q, by simpa only [q, SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right], hq,
        ?_, p.snd_cons (hAdj e he)⟩
      rcases (hchild e he).2.2 with hroot | hne
      · exact Or.inl hroot
      · right
        intro hv
        have heq := ht.eq_snd_of_adj_start hq (inverseEnd_adj R white d) hv
        have heq' := (heq.trans (p.snd_cons (hAdj e he))).symm
        exact hne (inverseEnd_eq_both R white (hchild e he).1 hd (hchild e he).2.1 heq')
    change (u :: children.flatMap (inverseTraversalVertices R k false (!white))).Nodup ∧ _
    constructor
    · apply List.nodup_cons.mpr
      constructor
      · intro hu
        obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hu
        obtain ⟨p, _, hp, _, hsnd⟩ := hpath e he u hs
        have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hp
        have heq : p.snd = u := by rw [hnil.eq_nil]; rfl
        exact (hAdj e he).ne (heq.symm.trans hsnd)
      · refine List.nodup_flatMap.mpr ⟨fun e he => (ih false (!white) e (hchild e he).1).1, ?_⟩
        apply hchildren.1.imp_of_mem
        intro a b ha hb hab x hxa hxb
        obtain ⟨p, _, hp, _, hps⟩ := hpath a ha x hxa
        obtain ⟨q, _, hq, _, hqs⟩ := hpath b hb x hxb
        have he : p = q := congrArg Subtype.val
          ((ht.subsingleton_path u x).elim ⟨p, hp⟩ ⟨q, hq⟩)
        rw [he] at hps
        exact hab (inverseEnd_eq_both R white (hchild a ha).1 (hchild b hb).1
          ((hchild a ha).2.1.trans (hchild b hb).2.1.symm) (hps.symm.trans hqs))
    · intro v
      change v ∈ u :: children.flatMap (inverseTraversalVertices R k false (!white)) ↔ _
      rw [List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨e, he, hv⟩)
        · obtain ⟨p, hp, hh, ha⟩ := hnil root white d
          exact ⟨p, by omega, hh, ha⟩
        · obtain ⟨p, hlen, hp, havoid, _⟩ := hpath e he v hv
          exact ⟨p, hlen, hp, havoid⟩
      · rintro ⟨p, hlen, hp, havoid⟩
        cases p with
        | nil => exact Or.inl rfl
        | @cons _ y _ h p =>
          obtain ⟨e, hes, heu, hey⟩ := inverseEnd_adj_index R white d y h
          have hem : e ∈ children := by
            apply (hchildren.2 e).mpr
            refine ⟨hes, heu, ?_⟩
            refine havoid.imp_right (fun ha he => ha ?_)
            subst e
            rw [hey]
            exact List.mem_cons_of_mem _ p.start_mem_support
          have hp' := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
          apply Or.inr
          refine ⟨e, hem, (ih false (!white) e hes).2 _ |>.mpr ?_⟩
          simp only [SimpleGraph.Walk.length_cons] at hlen
          subst y
          exact ⟨p, by omega, hp'.1, Or.inr (by
            simpa only [Bool.not_not, heu] using hp'.2)⟩

theorem rawExpandedMobile_size_of_incidence {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawExpandedMobile R).size = m + 1 := by
  classical
  let G := inverseGraph R
  let L := inverseTraversalVertices R m true true (rawRootSource R)
  let : Fintype (InverseVertex R) := Fintype.ofFinite _
  have hcard : Fintype.card (InverseVertex R) = m + 1 := by
    rw [← Nat.card_eq_fintype_card, card_inverseVertex R]
  have h := inverseTraversal_spec R m true true (rawRootSource R) (rawRootSource_isDescent R)
  have hall (v : InverseVertex R) : v ∈ L := by
    apply (h.2 v).mpr
    obtain ⟨p, hp, _⟩ := (inverseIncidenceGraph_isTree R).existsUnique_path
      (inverseEnd R true (rawRootSource R)) v
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, hcard] at hlen
    exact ⟨p, by omega, hp, Or.inl rfl⟩
  have hfin : L.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => by simpa using hall v)
  change (rawMobileDataAux R m true true (rawRootSource R)).tree.size = m + 1
  rw [← inverseTraversal_length, ← show L.toFinset.card = L.length from
    List.toFinset_card_of_nodup h.1, hfin, Finset.card_univ, hcard]

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxInverseCounts.
/-!
# White vertices of the inverse tree

Counting the white endpoints in the incidence traversal counts the even-depth
vertices of the expanded tree. JS collapse sends them to the leaves.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven)

def addressParity (white : Bool) (a : List ℕ) : Bool :=
  a.length % 2 == (if white then 0 else 1)

theorem addressParity_cons (white : Bool) (i : ℕ) (a : List ℕ) :
    addressParity white (i :: a) = addressParity (!white) a := by
  cases white <;> apply Bool.eq_iff_iff.mpr <;> simp [addressParity] <;> omega

theorem inverseTraversal_count_white {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseTraversalVertices R k root white d).countP Sum.isLeft =
      (rawMobileDataAux R k root white d).tree.vertices.countP (addressParity white) := by
  induction k generalizing root white d with
  | zero => cases white <;> simp [inverseTraversalVertices, rawMobileDataAux,
      inverseEnd, leaf, addressParity]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let t (c : Fin (2 * m)) := (rawMobileDataAux R k false (!white) c).tree
    have hnode : (rawMobileDataAux R (k + 1) root white d).tree = node (cs.map t) := by
      simp only [rawMobileDataAux, List.map_map, Function.comp_def, cs, t]
    have hcount : Sum.isLeft (inverseEnd R white d) = addressParity white [] := by
      cases white <;> rfl
    rw [inverseTraversalVertices, hnode, vertices_node, List.countP_cons, List.countP_cons,
      hcount, List.countP_flatMap, List.countP_flatten]
    congr 1
    apply congrArg List.sum
    apply List.ext_getElem (by simp [cs])
    intro i hi hi'
    have hcs : i < cs.length := by simpa [cs] using hi
    simp only [List.getElem_map, List.getElem_mapIdx, List.countP_map, Function.comp_def]
    rw [ih false (!white) (cs[i]'hcs)]
    apply List.countP_congr
    intro a _
    rw [addressParity_cons]

theorem card_expandedWhiteVertex (t : PlaneTree) :
    Nat.card (ExpandedWhiteVertex t) = t.vertices.countP (addressParity true) := by
  classical
  let F := t.vertices.toFinset.filter (fun a => Even a.length)
  let E : ExpandedWhiteVertex t ≃ {u // u ∈ F} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (t.vertices.toFinset.filter (fun a => Even a.length)).card = _
  rw [(nodup_vertices t).card_eq_countP]
  apply List.countP_congr
  intro a _
  simp [addressParity, Nat.even_iff]

theorem rawExpandedMobile_card_white {m : ℕ} (R : RawOrientedPointedMap m) :
    Nat.card (ExpandedWhiteVertex (rawExpandedMobile R)) = Nat.card (NonpointVertex R) := by
  classical
  let d := rawRootSource R
  let L := inverseTraversalVertices R m true true d
  let : Fintype (InverseVertex R) := Fintype.ofFinite _
  let F := Finset.univ.filter (fun v : InverseVertex R => v.isLeft)
  let E : NonpointVertex R ≃ {v // v ∈ F} :=
    { toFun := fun v => ⟨Sum.inl v, by simp [F]⟩
      invFun := fun v => v.1.getLeft ((Finset.mem_filter.mp v.2).2)
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Sum.inl_getLeft v.1 _) }
  have h := inverseTraversal_spec R m true true d (rawRootSource_isDescent R)
  have hall (v : InverseVertex R) : v ∈ L := by
    apply (h.2 v).mpr
    obtain ⟨p, hp, _⟩ := (inverseIncidenceGraph_isTree R).existsUnique_path (inverseEnd R true d) v
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, card_inverseVertex R] at hlen
    exact ⟨p, by omega, hp, Or.inl rfl⟩
  have hL : L.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => by simpa using hall v)
  have hcard : Nat.card (NonpointVertex R) = F.card := by
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hfin := h.1.card_eq_countP (P := fun v : InverseVertex R => v.isLeft)
  change (L.toFinset.filter _).card = _ at hfin
  rw [hL] at hfin
  rw [card_expandedWhiteVertex]
  change (rawMobileDataAux R m true true d).tree.vertices.countP (addressParity true) = _
  rw [← inverseTraversal_count_white R m true true d, hcard, hfin]
  apply List.countP_congr
  intro a _
  cases a <;> rfl

theorem rawInverseTree_degreeCount_zero {m : ℕ} (R : RawOrientedPointedMap m) :
    (jsCollapseEven (rawExpandedMobile R)).degreeCount 0 + 1 = rawVertexCount R.rotation := by
  classical
  rw [← natCard_leaves, ← Nat.card_congr (jsWhiteLeafEquiv (rawExpandedMobile R)),
    rawExpandedMobile_card_white, ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe R.point)

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxInverseContour.
/-!
# The decorated inverse contour

Each contour address is paired with the dart of the outgoing incidence. At the terminal
root visit the original root incidence is used. All visits to a white vertex have the
same map distance.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsExpandEven_jsCollapseEven)

def inverseContourTrace {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List (List ℕ × Fin (2 * m))
  | 0, _, _, d => [([], d)]
  | k + 1, root, white, d =>
    ((rawMobileChildren R root white d).mapIdx (fun i e =>
      ([], e) :: (inverseContourTrace R k false (!white) e).map
        (fun (a, c) => (i :: a, c)))).flatten
      ++ [([], d)]

theorem map_mapIdx_apply {A B C : Type*} (l : List A) (f : ℕ → A → B) (g : B → C) :
    (l.mapIdx f).map g = l.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map, List.getElem_mapIdx]

theorem flatten_cons_blocks {A B : Type*} (l : List A) (f : ℕ → A → List B) (d : B) :
    (l.mapIdx (fun i x => d :: f i x)).flatten ++ [d] =
      d :: (l.mapIdx (fun i x => f i x ++ [d])).flatten := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.cons_append, List.append_assoc]
    rw [ih]
    rfl

theorem inverseContourTrace_addresses {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseContourTrace R k root white d).map Prod.fst =
      (rawMobileDataAux R k root white d).tree.vertexContour := by
  induction k generalizing root white d with
  | zero => simp [inverseContourTrace, rawMobileDataAux]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let t (e : Fin (2 * m)) := (rawMobileDataAux R k false (!white) e).tree
    let f (i : ℕ) (e : Fin (2 * m)) := (t e).vertexContour.map (List.cons i)
    have hnode : (rawMobileDataAux R (k + 1) root white d).tree = node (cs.map t) := by
      simp only [rawMobileDataAux, List.map_map, Function.comp_def, cs, t]
    rw [inverseContourTrace, List.map_append, List.map_flatten, map_mapIdx_apply, hnode,
      vertexContour_node]
    have hf : cs.mapIdx (fun i e =>
        (([], e) :: (inverseContourTrace R k false (!white) e).map
          (fun (a, c) => (i :: a, c))).map Prod.fst) = cs.mapIdx (fun i e => [] :: f i e) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hcs : i < cs.length := by simpa only [List.length_mapIdx] using hi
      simp only [List.getElem_mapIdx, List.map_cons, List.map_map, Function.comp_def]
      congr 1
      unfold f t
      rw [← ih false (!white) (cs[i]'hcs)]
      simp only [List.map_map, Function.comp_def]
    have hg : ((cs.map t).mapIdx (fun i s => s.vertexContour.map (List.cons i) ++ [[]])) =
        cs.mapIdx (fun i e => f i e ++ [[]]) := by
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_mapIdx, List.getElem_map, f]
    change ((cs.mapIdx _).flatten ++ [[]]) = _
    rw [hf, hg, flatten_cons_blocks]

theorem inverseContourTrace_darts {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (inverseContourTrace R k root white d).map Prod.snd =
      (rawMobileDataAux R k root white d).contourDarts ++ [d] := by
  induction k generalizing root white d with
  | zero => rfl
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    rw [inverseContourTrace, List.map_append, List.map_flatten, map_mapIdx_apply, rawMobileDataAux]
    simp only [List.map_singleton, List.flatMap, List.map_map, Function.comp_def]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi _
    have hcs : i < cs.length := by simpa only [List.length_mapIdx, cs] using hi
    simp only [List.getElem_mapIdx, List.getElem_map, List.map_cons, List.map_map,
      Function.comp_def]
    change cs[i]'hcs :: (inverseContourTrace R k false (!white) (cs[i]'hcs)).map Prod.snd = _
    rw [ih]
    rfl

theorem rawDistance_eq_of_end_eq {m : ℕ} (R : RawOrientedPointedMap m)
    {a b : Fin (2 * m)} (ha : isDescent R a = true) (hb : isDescent R b = true)
    (h : inverseEnd R true a = inverseEnd R true b) : rawDistance R a = rawDistance R b := by
  simp only [inverseEnd, ite_true, descentOf, dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq] at h
  have he := congrArg Subtype.val h
  change orbit R.rotation.vertex a = orbit R.rotation.vertex b at he
  unfold rawDistance
  rw [he]

theorem inverseContourTrace_white_label {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : List ℕ) (u v : Fin (2 * m)) (ha : addressParity white a = true)
    (hu : (a, u) ∈ inverseContourTrace R k root white d)
    (hv : (a, v) ∈ inverseContourTrace R k root white d) : rawDistance R u = rawDistance R v := by
  induction k generalizing root white d a u v with
  | zero =>
    simp only [inverseContourTrace, List.mem_singleton, Prod.mk.injEq] at hu hv
    rw [hu.2, hv.2]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    have hblock (a : List ℕ) (u : Fin (2 * m))
        (hu : (a, u) ∈ inverseContourTrace R (k + 1) root white d) :
        (a = [] ∧ (u = d ∨ u ∈ cs)) ∨ ∃ (i : ℕ) (hi : i < cs.length) (b : List ℕ),
          a = i :: b ∧ (b, u) ∈ inverseContourTrace R k false (!white) cs[i] := by
      simp only [inverseContourTrace, List.mem_append, List.mem_singleton, List.mem_flatten,
        Prod.mk.injEq] at hu
      rcases hu with ⟨l, hl, hu⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hl
        rcases List.mem_cons.mp hu with he | hu
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact Or.inl ⟨rfl, Or.inr (List.getElem_mem hi)⟩
        · obtain ⟨⟨b, v⟩, hmem, h⟩ := List.mem_map.mp hu
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr ⟨i, hi, b, rfl, hmem⟩
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
    cases a with
    | nil =>
      have hw : white = true := by cases white <;> simp [addressParity] at ha ⊢
      subst white
      have hdist (u : Fin (2 * m)) (hu : ([], u) ∈ inverseContourTrace R (k + 1) root true d) :
          rawDistance R u = rawDistance R d := by
        rcases hblock [] u hu with ⟨_, rfl | hm⟩ | ⟨_, _, _, hh, _⟩
        · rfl
        · have hx := (rawMobileChildren_spec R root true d hd).2 u |>.mp hm
          exact rawDistance_eq_of_end_eq R hx.1 hd hx.2.1
        · cases hh
      exact (hdist u hu).trans (hdist v hv).symm
    | cons i b =>
      obtain ⟨i₁, hi₁, b₁, he, hm₁⟩ := (hblock (i :: b) u hu).resolve_left (by simp)
      obtain ⟨i₂, hi₂, b₂, he', hm₂⟩ := (hblock (i :: b) v hv).resolve_left (by simp)
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he'
      exact ih false (!white) cs[i] ((rawMobileChildren_spec R root white d hd).2 _ |>.mp
        (List.getElem_mem hi₁)).1 b u v ((addressParity_cons white i b).symm.trans ha) hm₁ hm₂

def rawCornerDistance {m : ℕ} (R : RawOrientedPointedMap m) (j : ℕ) : ℤ :=
  rawDistance R ((rawMobileData R).contourDarts[2 * j]?.getD (rawRootSource R))

theorem rawContourDarts_length {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawMobileData R).contourDarts.length = 2 * m := by
  have h := rawMobileDataAux_length_add_two R m true true (rawRootSource R)
  change (rawMobileData R).contourDarts.length + 2 = 2 * (rawExpandedMobile R).size at h
  rw [rawExpandedMobile_size_of_incidence] at h
  omega

theorem rawCornerDistance_congr {m : ℕ} (R : RawOrientedPointedMap m) (a b : ℕ)
    (ha : a ≤ m) (hb : b ≤ m)
    (h : (rawExpandedMobile R).vertexContour[2 * a]? =
      (rawExpandedMobile R).vertexContour[2 * b]?) :
    rawCornerDistance R a = rawCornerDistance R b := by
  let d := rawRootSource R
  let L := inverseContourTrace R m true true d
  let t := rawExpandedMobile R
  have haddr : L.map Prod.fst = t.vertexContour := inverseContourTrace_addresses R m true true d
  have hdarts : L.map Prod.snd = (rawMobileData R).contourDarts ++ [d] :=
    inverseContourTrace_darts R m true true d
  have hlen : L.length = 2 * m + 1 := by
    rw [← List.length_map Prod.fst, haddr, length_vertexContour,
      show t.size = m + 1 from rawExpandedMobile_size_of_incidence R]
    omega
  have hidx (j : ℕ) (hj : j ≤ m) : 2 * j < L.length := by omega
  have haddr' (j : ℕ) (hj : j ≤ m) : t.vertexContour[2 * j]? = some (L[2 * j]'(hidx j hj)).1 := by
    rw [← haddr, List.getElem?_map, List.getElem?_eq_getElem (hidx j hj)]
    rfl
  have hdarts' (j : ℕ) (hj : j ≤ m) : rawCornerDistance R j =
      rawDistance R (L[2 * j]'(hidx j hj)).2 := by
    let D := (rawMobileData R).contourDarts
    have hl : D.length = 2 * m := rawContourDarts_length R
    have he := congrArg (fun xs : List (Fin (2 * m)) => xs[2 * j]?) hdarts
    rw [List.getElem?_map, List.getElem?_eq_getElem (hidx j hj)] at he
    apply congrArg (rawDistance R)
    change D[2 * j]?.getD d = _
    change some (L[2 * j]'(hidx j hj)).2 = (D ++ [d])[2 * j]? at he
    by_cases hlt : 2 * j < D.length
    · rw [List.getElem?_append_left hlt] at he
      rw [← he]
      rfl
    · have hjm : j = m := by omega
      rw [List.getElem?_append_right (by omega), show 2 * j - D.length = 0 by omega] at he
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (Option.some.inj he).symm
  rw [haddr' a ha, haddr' b hb, Option.some.injEq] at h
  have hpar : addressParity true (L[2 * a]'(hidx a ha)).1 = true := by
    have hbound : 2 * a < t.vertexContour.length := by
      rw [← haddr, List.length_map]
      exact hidx a ha
    have hh := vertexContour_parity t (2 * a) hbound
    have he : (L[2 * a]'(hidx a ha)).1.length % 2 = 0 := by
      have heq := haddr' a ha
      rw [List.getElem?_eq_getElem hbound, Option.some.injEq] at heq
      rw [← heq]
      omega
    simp [addressParity, he]
  rw [hdarts' a ha, hdarts' b hb]
  apply inverseContourTrace_white_label R m true true d (rawRootSource_isDescent R) _ _ _ hpar
  · exact List.getElem_mem _
  · rw [h]
    exact List.getElem_mem _

theorem rightmostLeafProjection_last_child (L : WellLabelledPlaneTree)
    (u : L.tree.Vertex) (h : 0 < outdegree u) :
    rightmostLeafProjection L (L.tree.dfsEquiv.symm
      (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩)) =
      rightmostLeafProjection L (L.tree.dfsEquiv.symm u) := by
  let v := childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  apply Subtype.ext
  apply Subtype.ext
  unfold rightmostLeafProjection
  simp only [Equiv.apply_symm_apply]
  change v.1 ++ rightmostLeafAddress (subtree v) = u.1 ++ rightmostLeafAddress (subtree u)
  cases htu : subtree u with
  | node ts =>
    cases ts using List.reverseRecOn with
    | nil => simp [outdegree, htu] at h
    | append_singleton ts r =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, htu]
      have hval : v.1 = u.1 ++ [ts.length] := by change _ ++ [outdegree u - 1] = _; simp [hd]
      have hfr : L.tree.fringe? v.1 = some r := by
        rw [hval, fringe?_append, fringe_subtree, htu, Option.bind_some, fringe?_node_cons]
        simp
      have hv : subtree v = r := (fringe_subtree v).symm.trans hfr |> Option.some.inj
      rw [hval, hv, rightmostLeafAddress_node, List.append_assoc]
      rfl

theorem collapsed_last_child_corner_eq (t : PlaneTree) (u : (jsCollapseEven t).Vertex)
    (h : 0 < outdegree u) :
    t.vertexContour[2 * ((jsCollapseEven t).dfsEquiv.symm
      (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩)).val]? =
      t.vertexContour[2 * ((jsCollapseEven t).dfsEquiv.symm u).val]? := by
  let L : WellLabelledPlaneTree :=
    ⟨jsCollapseEven t, fun _ => 0, rfl, fun _ _ => by decide,
      fun _ _ _ => by decide, fun _ _ => rfl⟩
  let a := L.tree.dfsEquiv.symm (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩)
  let b := L.tree.dfsEquiv.symm u
  have hW : expandedWhiteCorner L a = expandedWhiteCorner L b := by
    apply (expandedLeafEquiv L.tree).injective
    change bdgjsWhiteContourLeaf L a = bdgjsWhiteContourLeaf L b
    rw [bdgjs_whiteContour_projection, bdgjs_whiteContour_projection]
    exact rightmostLeafProjection_last_child L u h
  have hAddr := congrArg (fun x : ExpandedWhiteVertex (jsExpandEven L.tree) => x.1.1) hW
  have he : (jsExpandEven L.tree).vertexContour[2 * a.val]? =
      (jsExpandEven L.tree).vertexContour[2 * b.val]? := by
    change (mobileContour (jsExpandEven L.tree))[2 * a.val]? =
      (mobileContour (jsExpandEven L.tree))[2 * b.val]?
    rw [List.getElem?_eq_getElem (mobileContour_white_bound L a),
      List.getElem?_eq_getElem (mobileContour_white_bound L b)]
    exact congrArg some hAddr
  have htree : jsExpandEven L.tree = t := jsExpandEven_jsCollapseEven t
  change t.vertexContour[2 * a.val]? = t.vertexContour[2 * b.val]?
  rw [← htree]
  exact he

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContourEnumeration.
/-!
# Enumeration of descents by white contour positions

Every incidence lies on a path from the root. The contour traverses each visited
incidence in both directions, including once at an even position.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem inverseEnd_eq_of_edge_eq {m : ℕ} (R : RawOrientedPointedMap m)
    {a d : Fin (2 * m)} (ha : isDescent R a = true) (hd : isDescent R d = true)
    (white : Bool) (h : s(inverseEnd R white a, inverseEnd R (!white) a) =
      s(inverseEnd R true d, inverseEnd R false d)) : a = d := by
  cases white
  · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · cases h
    · exact inverseEnd_eq_both R false ha hd h₁ h₂
  · rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h, _⟩
    · exact inverseEnd_eq_both R true ha hd h₁ h₂
    · cases h

theorem rawContourDarts_mem_of_path {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : DescendingDart R) {v : InverseVertex R}
    (p : (inverseGraph R).Walk (inverseEnd R white d) v)
    (hlen : p.length ≤ k) (hp : p.IsPath)
    (havoid : root = true ∨ inverseEnd R (!white) d ∉ p.support)
    (ha : s(inverseEnd R true a.1, inverseEnd R false a.1) ∈ p.edges) :
    a.1 ∈ (rawMobileDataAux R k root white d).contourDarts := by
  induction k generalizing d root white v with
  | zero =>
    cases p with
    | nil => simp at ha
    | cons h p => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  | succ k ih =>
    cases p with
    | nil => simp at ha
    | @cons _ y _ h p =>
      obtain ⟨e, hes, heu, hey⟩ := inverseEnd_adj_index R white d y h
      have hem : e ∈ rawMobileChildren R root white d := by
        apply (rawMobileChildren_spec R root white d hd).2 e |>.mpr
        refine ⟨hes, heu, ?_⟩
        refine havoid.imp_right (fun ha he => ha ?_)
        subst e
        rw [hey]
        exact List.mem_cons_of_mem _ p.start_mem_support
      simp only [rawMobileDataAux, List.flatMap_map]
      apply List.mem_flatMap.mpr
      refine ⟨e, hem, ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at ha
      rcases ha with ha | ha
      · have he : e = a.1 := inverseEnd_eq_of_edge_eq R hes a.2 white
          (by rw [heu, hey]; exact ha.symm)
        simp [he]
      · have hpp := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
        simp only [SimpleGraph.Walk.length_cons] at hlen
        subst y
        have hx := ih false (!white) e hes p (by omega) hpp.1
          (Or.inr (by simpa only [Bool.not_not, heu] using hpp.2)) ha
        simp [hx]

theorem rawContourDarts_has_descent {m : ℕ} (R : RawOrientedPointedMap m)
    (a : DescendingDart R) : a.1 ∈ (rawMobileData R).contourDarts := by
  let G := inverseGraph R
  let r := inverseEnd R true (rawRootSource R)
  let v := inverseEnd R true a.1
  let w := inverseEnd R false a.1
  have h : G.Adj v w := inverseEnd_adj R true a.1
  have ht := inverseIncidenceGraph_isTree R
  obtain ⟨p, hp, _⟩ := ht.existsUnique_path r v
  obtain ⟨q, hq, _⟩ := ht.existsUnique_path r w
  have htake {x : InverseVertex R} (p : G.Walk r x) (hp : p.IsPath)
      (hx : s(v, w) ∈ p.edges) : a.1 ∈ (rawMobileData R).contourDarts := by
    classical
    let : Fintype (InverseVertex R) := Fintype.ofFinite _
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, card_inverseVertex R] at hlen
    exact rawContourDarts_mem_of_path R m true true (rawRootSource R) (rawRootSource_isDescent R)
      a p (by omega) hp (Or.inl rfl) hx
  by_cases hv : v ∈ q.support
  · apply htake q hq
    rw [ht.isAcyclic.path_concat hp hq h hv, SimpleGraph.Walk.edges_concat]
    simp
  · have hw : w ∈ p.support :=
      ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq h hv
    apply htake p hp
    rw [ht.isAcyclic.path_concat hq hp h.symm hw, SimpleGraph.Walk.edges_concat,
      List.concat_eq_append]
    exact List.mem_append_right _ (List.mem_singleton.mpr Sym2.eq_swap)

theorem rawContourDarts_isDescent {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : Fin (2 * m)) (ha : a ∈ (rawMobileDataAux R k root white d).contourDarts) :
    isDescent R a = true := by
  induction k generalizing root white d with
  | zero => simp [rawMobileDataAux] at ha
  | succ k ih =>
    simp only [rawMobileDataAux, List.flatMap_map] at ha
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    have hes := ((rawMobileChildren_spec R root white d hd).2 e |>.mp he).1
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (rfl | ha) | rfl
    · exact hes
    · exact ih false (!white) e hes ha
    · exact hes

def OccursAtParity {D : Type*} (l : List D) (a : D) (b : Fin 2) : Prop :=
  ∃ (i : ℕ) (hi : i < l.length), i % 2 = b.1 ∧ l[i] = a

theorem occursAtParity_append_left {D : Type*} {l r : List D} {a : D} {b : Fin 2}
    (h : OccursAtParity l a b) : OccursAtParity (l ++ r) a b := by
  obtain ⟨i, hi, hb, he⟩ := h
  exact ⟨i, by simp only [List.length_append]; omega, hb,
    (List.getElem_append_left hi).trans he⟩

theorem occursAtParity_append_right {D : Type*} {l r : List D} {a : D} {b : Fin 2}
    (hl : l.length % 2 = 0) (h : OccursAtParity r a b) : OccursAtParity (l ++ r) a b := by
  obtain ⟨i, hi, hb, he⟩ := h
  refine ⟨l.length + i, by simpa, ?_, ?_⟩
  · omega
  · simp only [List.getElem_append_right (Nat.le_add_right l.length i), Nat.add_sub_cancel_left]
    exact he

theorem rawContourDarts_even_length {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R k root white d).contourDarts.length % 2 = 0 := by
  have h := rawMobileDataAux_length_add_two R k root white d
  omega

theorem rawContourDarts_occursAtParity {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d a : Fin (2 * m))
    (ha : a ∈ (rawMobileDataAux R k root white d).contourDarts)
    (b : Fin 2) : OccursAtParity (rawMobileDataAux R k root white d).contourDarts a b := by
  induction k generalizing root white d b with
  | zero => simp [rawMobileDataAux] at ha
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let L (e : Fin (2 * m)) := (rawMobileDataAux R k false (!white) e).contourDarts
    let block (e : Fin (2 * m)) := e :: (L e ++ [e])
    have hlist : (rawMobileDataAux R (k + 1) root white d).contourDarts = cs.flatMap block := by
      simp only [rawMobileDataAux, List.flatMap_map, cs, block, L,
        List.cons_append, List.nil_append]
    rw [hlist] at ha ⊢
    obtain ⟨e, hem, ham⟩ := List.mem_flatMap.mp ha
    obtain ⟨pre, post, hcs, _⟩ := List.eq_append_cons_of_mem hem
    have hEven (es : List (Fin (2 * m))) : (es.flatMap block).length % 2 = 0 := by
      induction es with
      | nil => rfl
      | cons c es ih =>
        have h := rawContourDarts_even_length R k false (!white) c
        change (L c).length % 2 = 0 at h
        have hlen : (block c).length = (L c).length + 2 := by simp [block, Nat.add_assoc]
        rw [List.flatMap_cons, List.length_append, hlen]
        omega
    rw [hcs, List.flatMap_append, List.flatMap_cons]
    apply occursAtParity_append_right (hEven pre)
    apply occursAtParity_append_left
    have hLe : (L e).length % 2 = 0 := rawContourDarts_even_length R k false (!white) e
    change a ∈ e :: (L e ++ [e]) at ham
    by_cases he : a = e
    · subst a
      by_cases hb : b.1 = 0
      · exact ⟨0, by simp [block], hb.symm, rfl⟩
      · have hb' : b.1 = 1 := by have := b.2; omega
        refine ⟨(L e).length + 1, by simp [block], by omega, ?_⟩
        simp [block, List.getElem_append_right (Nat.le_refl (L e).length)]
    · have hmem : a ∈ L e := by simpa [he] using ham
      let c : Fin 2 := ⟨1 - b.1, by omega⟩
      obtain ⟨i, hi, hc, heq⟩ := ih false (!white) e hmem c
      change i % 2 = 1 - b.1 at hc
      change i < (L e).length at hi
      have hlen : (block e).length = (L e).length + 2 := by simp [block, Nat.add_assoc]
      refine ⟨i + 1, by rw [hlen]; omega, ?_, ?_⟩
      · have := b.2
        omega
      · simpa only [block, List.getElem_cons_succ, List.getElem_append_left hi] using heq

def rawContourDescent {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    DescendingDart R :=
  let h : 2 * i.1 < (rawMobileData R).contourDarts.length := by
    rw [rawContourDarts_length]
    have := i.2
    omega
  ⟨(rawMobileData R).contourDarts[2 * i.1]'h,
    rawContourDarts_isDescent R m true true (rawRootSource R) (rawRootSource_isDescent R) _
      (List.getElem_mem h)⟩

def rawContourDescentEquiv {m : ℕ} (R : RawOrientedPointedMap m) :
    Fin m ≃ DescendingDart R :=
  Equiv.ofBijective (rawContourDescent R) (by
    have hs : Function.Surjective (rawContourDescent R) := by
      intro a
      obtain ⟨k, hk, hp, hdata⟩ := rawContourDarts_occursAtParity R m true true (rawRootSource R)
        a.1 (rawContourDarts_has_descent R a) ⟨0, by decide⟩
      change k % 2 = 0 at hp
      change k < (rawMobileData R).contourDarts.length at hk
      rw [rawContourDarts_length] at hk
      let i : Fin m := ⟨k / 2, by omega⟩
      refine ⟨i, Subtype.ext ?_⟩
      change (rawMobileData R).contourDarts[2 * i.1]'(_) = a.1
      have he : 2 * i.1 = k := by dsimp [i]; omega
      rw [getElem_congr_idx he]
      exact hdata
    let e := Finite.equivFinOfCardEq (card_descendingDart R)
    have h := e.surjective.comp hs
    exact ⟨fun _ _ he => (Finite.injective_iff_surjective.mpr h) (congrArg e he), hs⟩)

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxReinsertion.
/-!
# Relabelling the paired darts for reinsertion

An enumeration of the descents determines the relabelling of all darts. The edge
involutions commute with it, and the signed root is determined by the first descent.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def pairedRelabelDart {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (d : Fin (2 * m)) : Fin (2 * m) :=
  let a := (e ⟨d.1 / 2, by have := d.2; omega⟩).1
  if d.1 % 2 = 0 then a else R.rotation.edge a

theorem pairedRelabelDart_source {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) :
    pairedRelabelDart R e (sourceDart i) = (e i).1 := by
  simp [pairedRelabelDart, sourceDart]

theorem pairedRelabelDart_target {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) :
    pairedRelabelDart R e (targetDart i) = R.rotation.edge (e i).1 := by
  have hi : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin m) = i := by
    apply Fin.ext
    change (2 * i.1 + 1) / 2 = i.1
    omega
  simp [pairedRelabelDart, targetDart, hi]

theorem pairedRelabelDart_bijective {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) : Function.Bijective (pairedRelabelDart R e) := by
  have hs := pairedRelabelDart_source R e
  have ht := pairedRelabelDart_target R e
  constructor
  · intro a b hab
    obtain ⟨i, rfl | rfl⟩ := source_or_target a <;>
      obtain ⟨j, rfl | rfl⟩ := source_or_target b
    · rw [hs, hs] at hab
      exact congrArg sourceDart (e.injective (Subtype.ext hab))
    · rw [hs, ht] at hab
      have h := congrArg (isDescent R) hab
      rw [(e i).2, isDescent_edge, (e j).2] at h
      cases h
    · rw [ht, hs] at hab
      have h := congrArg (isDescent R) hab
      rw [isDescent_edge, (e i).2, (e j).2] at h
      cases h
    · rw [ht, ht] at hab
      exact congrArg targetDart (e.injective (Subtype.ext (R.rotation.edge.injective hab)))
  · intro d
    cases h : isDescent R d with
    | true =>
      obtain ⟨i, hi⟩ := e.surjective ⟨d, h⟩
      exact ⟨sourceDart i, (hs i).trans (congrArg Subtype.val hi)⟩
    | false =>
      have h' : isDescent R (R.rotation.edge d) = true := by
        rw [isDescent_edge, h]
        rfl
      obtain ⟨i, hi⟩ := e.surjective ⟨R.rotation.edge d, h'⟩
      refine ⟨targetDart i, (ht i).trans ?_⟩
      rw [show (e i).1 = R.rotation.edge d from congrArg Subtype.val hi,
        R.rotation.edge_involutive]

def pairedRelabel {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) : Equiv.Perm (Fin (2 * m)) :=
  Equiv.ofBijective (pairedRelabelDart R e) (pairedRelabelDart_bijective R e)

theorem pairedRelabel_source {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) : pairedRelabel R e (sourceDart i) = (e i).1 :=
  pairedRelabelDart_source R e i

theorem pairedRelabel_target {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) :
    pairedRelabel R e (targetDart i) = R.rotation.edge (e i).1 :=
  pairedRelabelDart_target R e i

theorem pairedRelabel_edge {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (d : Fin (2 * m)) :
    pairedRelabel R e (pairedDartPerm m d) = R.rotation.edge (pairedRelabel R e d) := by
  obtain ⟨i, rfl | rfl⟩ := source_or_target d
  · rw [paired_source, pairedRelabel_target, pairedRelabel_source]
  · rw [paired_target, pairedRelabel_target, pairedRelabel_source, R.rotation.edge_involutive]

theorem pairedRelabel_root {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) (h : (e i).1 = rawRootSource R) :
    pairedRelabel R e (if rawRootSign R then sourceDart i else targetDart i) = R.rootDart := by
  cases hs : rawRootSign R with
  | true => rw [ite_eq_left (by decide), pairedRelabel_source, h, rawRootSource, ite_eq_left hs]
  | false =>
    rw [ite_eq_right (by decide), pairedRelabel_target, h, rawRootSource,
      ite_eq_right (by simp [hs]), R.rotation.edge_involutive]

theorem minimal_descending_target {m : ℕ} (R : RawOrientedPointedMap m)
    (d : DescendingDart R) (h : ∀ e : DescendingDart R, rawDistance R d.1 ≤ rawDistance R e.1) :
    orbit R.rotation.vertex (R.rotation.edge d.1) = R.point := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep R.point
  change orbit R.rotation.vertex p = R.point at hp
  have hz : rawDistance R p = 0 := by simp [rawDistance, hp]
  have hn : 0 ≤ rawDistance R (R.rotation.edge p) := by unfold rawDistance; positivity
  have he : rawDistance R (R.rotation.edge p) = 1 := by
    have hstep := mapDistance_step R p
    omega
  have hdes : isDescent R (R.rotation.edge p) = true := by
    unfold isDescent
    rw [R.rotation.edge_involutive, hz, he]
    decide
  have hle := h ⟨R.rotation.edge p, hdes⟩
  change rawDistance R d.1 ≤ rawDistance R (R.rotation.edge p) at hle
  have hstep : rawDistance R d.1 = rawDistance R (R.rotation.edge d.1) + 1 :=
    of_decide_eq_true d.2
  have hnonneg : 0 ≤ rawDistance R (R.rotation.edge d.1) := by unfold rawDistance; positivity
  have hzero : rawDistance R (R.rotation.edge d.1) = 0 := by omega
  apply (mapSimpleGraph_connected R.rotation).dist_eq_zero_iff.mp
  change ((mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex (R.rotation.edge d.1))
    R.point : ℤ) = 0 at hzero
  exact_mod_cast hzero

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxOrientation.
/-!
# Root orientation fibres

A point-preserving isomorphism of a connected bipartite rotation system preserves the
colour determined at the point. Its root dart can therefore never be sent to its partner.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem orbit_edge_eq_iff {m : ℕ} (R : BDGJSRotationSystem m)
    (a b : Fin (2 * m)) : orbit R.edge a = orbit R.edge b ↔ a = b ∨ a = R.edge b := by
  have hinv (d : Fin (2 * m)) : R.edge.symm d = R.edge d := by
    apply R.edge.injective
    rw [R.edge.apply_symm_apply, R.edge_involutive]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.eq.mp h.symm
    have hor (i : ℤ) : (R.edge ^ i) b = b ∨ (R.edge ^ i) b = R.edge b := by
      induction i using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ i ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (congrArg R.edge h)
        · rw [h, R.edge_involutive]
          exact Or.inl rfl
      | pred i ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        change R.edge.symm ((R.edge ^ (-(i : ℤ))) b) = b ∨
          R.edge.symm ((R.edge ^ (-(i : ℤ))) b) = R.edge b
        simp only [hinv]
        rcases ih with h | h
        · exact Or.inr (congrArg R.edge h)
        · rw [h, R.edge_involutive]
          exact Or.inl rfl
    simpa only [hk] using hor k
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
        (Equiv.Perm.SameCycle.refl R.edge b))

theorem color_eq_of_orbit {D : Type*} (p : Equiv.Perm D) (color : D → Bool)
    (hp : ∀ d, color (p d) = color d) {a b : D}
    (h : orbit p a = orbit p b) : color a = color b := by
  obtain ⟨i, hi⟩ := Quotient.eq.mp h
  have hpow (j : ℤ) (d : D) : color ((p ^ j) d) = color d := by
    induction j using Int.induction_on generalizing d with
    | zero => rfl
    | succ j ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hp]
    | pred j ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      change color (p.symm d) = color d
      rw [← hp (p.symm d), p.apply_symm_apply]
  rw [← hi, hpow]

theorem rawPointed_no_edge_reversal {m : ℕ} (O : RawOrientedPointedMap m) :
    ¬ RawOrientedMapIso O O.reverse := by
  rintro ⟨e, hα, hσ, hr, hp⟩
  let R := O.rotation
  change ∀ d, e (R.edge d) = R.edge (e d) at hα
  change ∀ d, e (R.vertex d) = R.vertex (e d) at hσ
  change orbitMap e hσ O.point = O.point at hp
  change e O.rootDart = R.edge O.rootDart at hr
  obtain ⟨color, he, hv⟩ := R.bipartite
  obtain ⟨p, hp'⟩ := Quotient.exists_rep O.point
  change orbit R.vertex p = O.point at hp'
  have hpColor : color (e p) = color p := by
    apply color_eq_of_orbit R.vertex color hv
    change orbitMap e hσ (orbit R.vertex p) = orbit R.vertex p
    simpa only [hp'] using hp
  have hcomm {f : Equiv.Perm (Fin (2 * m))} (hf : ∀ d, e (f d) = f (e d))
      (d : Fin (2 * m)) : e (f.symm d) = f.symm (e d) := by
    apply f.injective
    rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
  have hαinv (d : Fin (2 * m)) : color (R.edge.symm d) = !color d := by
    have h := he (R.edge.symm d)
    rw [R.edge.apply_symm_apply] at h
    cases hd : color d <;> cases hd' : color (R.edge.symm d) <;> simp_all
  have hσinv (d : Fin (2 * m)) : color (R.vertex.symm d) = color d := by
    rw [← hv (R.vertex.symm d), R.vertex.apply_symm_apply]
  obtain ⟨gs, hgs, hd⟩ := R.connected p O.rootDart
  have hstep (g : Equiv.Perm (Fin (2 * m))) (hg : g ∈ gs) (d : Fin (2 * m))
      (h : color (e d) = color d) : color (e (g d)) = color (g d) := by
    rcases hgs g hg with rfl | rfl | rfl | rfl
    · rw [hα, he, he, h]
    · rw [hcomm hα, hαinv, hαinv, h]
    · rw [hσ, hv, hv, h]
    · rw [hcomm hσ, hσinv, hσinv, h]
  have hfold (l : List (Equiv.Perm (Fin (2 * m)))) (hl : l ⊆ gs) (d : Fin (2 * m))
      (hin : color (e d) = color d) :
      color (e (l.foldl (fun d g => g d) d)) = color (l.foldl (fun d g => g d) d) := by
    induction l generalizing d with
    | nil => exact hin
    | cons g l ih =>
      exact ih (fun f hf => hl (List.mem_cons_of_mem g hf)) (g d)
        (hstep g (hl List.mem_cons_self) d hin)
  have h := hfold gs (fun _ h => h) p hpColor
  rw [hd, hr, he] at h
  cases hi : color O.rootDart <;> simp [hi] at h

theorem card_roots_of_raw {m : ℕ} (O : RawOrientedPointedMap m) :
    Nat.card (rootOrientations (RootedPointedBipartiteMap.ofRaw O.forget)) = 2 := by
  let M := RootedPointedBipartiteMap.ofRaw O.forget
  let P := OrientedRootedPointedBipartiteMap.ofRaw O
  let Q := OrientedRootedPointedBipartiteMap.ofRaw O.reverse
  have hn : P ≠ Q := fun h =>
    rawPointed_no_edge_reversal O (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp h)
  have hq : forgetRootOrientation Q = M := forgetRootOrientation_reverseRootOrientation P
  let f : Bool → rootOrientations M := fun b =>
    if b then ⟨Q, hq⟩ else ⟨P, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · exact (hn (congrArg Subtype.val h)).elim
      · exact (hn (congrArg Subtype.val h).symm).elim
      · rfl
    · rintro ⟨X, hx⟩
      revert hx
      refine Quotient.inductionOn X ?_
      intro S hs
      change RootedPointedBipartiteMap.ofRaw S.forget = M at hs
      obtain ⟨e, hα, hσ, hr, hp⟩ := RootedPointedBipartiteMap.ofRaw_eq_iff.mp hs
      change orbit O.rotation.edge (e S.rootDart) = orbit O.rotation.edge O.rootDart at hr
      rcases (orbit_edge_eq_iff O.rotation _ _).mp hr with hd | hd
      · refine ⟨false, Subtype.ext ?_⟩
        exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
          ⟨e, hα, hσ, hd, hp⟩).symm
      · refine ⟨true, Subtype.ext ?_⟩
        change OrientedRootedPointedBipartiteMap.ofRaw O.reverse =
          OrientedRootedPointedBipartiteMap.ofRaw S
        have hiso : RawOrientedMapIso S O.reverse := ⟨e, hα, hσ, hd, hp⟩
        exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr hiso).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- An un-oriented pointed map has exactly two oriented roots. -/
theorem card_rootOrientations_proof {m : ℕ} (M : RootedPointedBipartiteMap m) :
    Nat.card (rootOrientations M) = 2 := by
  induction M using Quotient.inductionOn with
  | _ R =>
    obtain ⟨d, hd⟩ := Quotient.exists_rep R.rootEdge
    let O : RawOrientedPointedMap m := ⟨R.rotation, d, R.point⟩
    have he : O.forget = R := by
      cases R with
      | mk rotation rootEdge point =>
        change orbit rotation.edge d = rootEdge at hd
        subst rootEdge
        rfl
    change Nat.card (rootOrientations (RootedPointedBipartiteMap.ofRaw R)) = _
    rw [← he]
    exact card_roots_of_raw O

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxTurns.
/-!
# Local turns in the inverse contour

The incident darts at a white vertex follow the vertex rotation. At a black vertex
they follow the inverse face rotation, retaining only the ascending boundary darts.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def SelectedTurn {D : Type*} (p : Equiv.Perm D) (keep : D → Bool) (a b : D) : Prop :=
  ∃ middle : List D, (a :: middle ++ [b]).IsChain (fun x y => p x = y) ∧
    ∀ x ∈ middle, keep x = false

theorem selectedTurns_filter {D : Type*} (p : Equiv.Perm D) (keep : D → Bool)
    (l : List D) (h : l.IsChain (fun x y => p x = y)) :
    (l.filter keep).IsChain (SelectedTurn p keep) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hs := ih h.tail
    cases hk : keep x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk] : ¬ keep x)]
      exact hs
    | true =>
      rw [List.filter_cons_of_pos hk]
      apply hs.cons
      intro y hy
      change (xs.filter keep).head? = some y at hy
      rw [List.head?_filter] at hy
      obtain ⟨_, pre, post, he, hm⟩ := List.find?_eq_some_iff_append.mp hy
      refine ⟨pre, ?_, fun a ha => by simpa using hm a ha⟩
      have he' : x :: xs = (x :: pre ++ [y]) ++ post := by
        rw [he]
        simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [he'] at h
      exact h.left_of_append

theorem dartCycle_closed_chain {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) :
    (dartCycle p d ++ [d]).IsChain (fun x y => p x = y) := by
  obtain ⟨r, _, hr, _, hc⟩ := dartCycle_period p d
  have he : dartCycle p d ++ [d] = (List.range (r + 1)).map (fun i => (p ^ i) d) := by
    rw [List.range_succ, List.map_append, List.map_singleton, hr, hc]
  rw [he]
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp only [List.getElem_map, List.getElem_range, pow_succ', Equiv.Perm.mul_apply]

theorem selectedTurn_distance {m : ℕ} (R : RawOrientedPointedMap m)
    (a b : Fin (2 * m)) (hb : isDescent R b = false)
    (h : SelectedTurn (facePerm R.rotation).symm (fun d => !isDescent R d) a b) :
    rawDistance R b ≥ rawDistance R a - 1 := by
  obtain ⟨l, hl, hkeep⟩ := h
  induction l generalizing a with
  | nil =>
    have he : (facePerm R.rotation).symm a = b := by simpa using hl
    have ha : rawDistance R (R.rotation.edge b) = rawDistance R a := by
      rw [← he, faceSymm_eq, R.rotation.edge_involutive, rawDistance_symm_vertex]
    rcases mapDistance_step R b with h | h
    · have hh : isDescent R b = true := decide_eq_true h
      rw [hb] at hh
      contradiction
    · omega
  | cons x xs ih =>
    have hpair := List.isChain_cons_cons.mp hl
    have hx : isDescent R x = true := by simpa using hkeep x List.mem_cons_self
    have hstep := rawDistance_faceSymm_of_descent R a (hpair.1.symm ▸ hx)
    rw [hpair.1] at hstep
    have hrest := ih x hpair.2 (fun d hd => hkeep d (List.mem_cons_of_mem _ hd))
    omega

def TurnDistance {m : ℕ} (R : RawOrientedPointedMap m) (white : Bool)
    (a b : Fin (2 * m)) : Prop :=
  if white then rawDistance R b = rawDistance R a
  else rawDistance R b ≥ rawDistance R a - 1

theorem rawMobileChildren_turns {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    ((if root then [] else [d]) ++ rawMobileChildren R root white d ++ [d]).IsChain
      (TurnDistance R white) := by
  let A := R.rotation.edge
  let q := facePerm R.rotation
  cases white
  · let keep := fun e => !isDescent R e
    let l := dartCycle q.symm (A d)
    have hAd : isDescent R (A d) = false := by rw [isDescent_edge, hd]; rfl
    have hkeep : keep (A d) = true := by simp [keep, hAd]
    let c := (l.filter keep).map A
    have hhead : ∃ cs, c = d :: cs := by
      unfold c l dartCycle
      rw [List.filter_cons_of_pos hkeep, List.map_cons, R.rotation.edge_involutive]
      exact ⟨_, rfl⟩
    have hraw : rawMobileChildren R root false d = if root then c else c.drop 1 := by
      have hc : c = (l.map A).filter (isDescent R) := by
        rw [List.filter_map]
        have he : keep = isDescent R ∘ A := funext (fun a => (isDescent_edge R a).symm)
        dsimp only [c]
        rw [he]
      rw [hc]
      rfl
    have heq : (if root then [] else [d]) ++ rawMobileChildren R root false d = c := by
      obtain ⟨cs, hcs⟩ := hhead
      cases root <;> simp [hraw, hcs]
    rw [heq]
    have h := selectedTurns_filter q.symm keep (l ++ [A d]) (dartCycle_closed_chain q.symm (A d))
    have hm : ((l ++ [A d]).filter keep).IsChain
        (fun a b => TurnDistance R false (A a) (A b)) := by
      apply h.imp_of_mem_imp
      intro a b ha hb hab
      have hb' : isDescent R b = false := by
        simpa [keep] using (List.mem_filter.mp hb).2
      have ha' : isDescent R a = false := by
        simpa [keep] using (List.mem_filter.mp ha).2
      have hs₁ : rawDistance R (A a) = rawDistance R a + 1 := by
        have h := isDescent_edge R a
        rw [ha'] at h
        have hh := of_decide_eq_true h
        simpa only [R.rotation.edge_involutive] using hh
      have hs₂ : rawDistance R (A b) = rawDistance R b + 1 := by
        have h := isDescent_edge R b
        rw [hb'] at h
        have hh := of_decide_eq_true h
        simpa only [R.rotation.edge_involutive] using hh
      have hle := selectedTurn_distance R a b hb' hab
      change rawDistance R (A b) ≥ rawDistance R (A a) - 1
      omega
    have hm' := (List.isChain_map A).mpr hm
    rw [List.filter_append, List.filter_cons_of_pos hkeep, List.filter_nil, List.map_append,
      List.map_singleton, R.rotation.edge_involutive] at hm'
    exact hm'
  · have hsame : ∀ a ∈ (if root then [] else [d]) ++ rawMobileChildren R root true d ++ [d],
        rawDistance R a = rawDistance R d := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · have he : a = d := by cases root <;> simp_all
          rw [he]
        · have hs := ((rawMobileChildren_spec R root true d hd).2 a).mp ha
          exact rawDistance_eq_of_end_eq R hs.1 hd hs.2.1
      · rw [List.mem_singleton.mp ha]
    apply List.isChain_iff_getElem.mpr
    intro i hi
    change rawDistance R _ = rawDistance R _
    exact (hsame _ (List.getElem_mem hi)).trans (hsame _ (List.getElem_mem _)).symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContourLabels.
/-!
# Distance labels along the inverse contour

The coloured contour records the departing endpoint of every incidence. The distance
bound between white visits follows by composing a black turn and a white turn.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def colouredDarts {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List (Bool × Fin (2 * m))
  | 0, _, _, _ => []
  | k + 1, root, white, d => (rawMobileChildren R root white d).flatMap fun e =>
    (white, e) :: (colouredDarts R k false (!white) e ++ [(!white, e)])

theorem colouredDarts_map {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) :
    (colouredDarts R k root white d).map Prod.snd =
      (rawMobileDataAux R k root white d).contourDarts := by
  induction k generalizing root white d with
  | zero => rfl
  | succ k ih =>
    simp only [colouredDarts, rawMobileDataAux, List.map_flatMap, List.flatMap_map,
      List.map_cons, List.map_append, List.map_nil, List.nil_append, List.cons_append, ih]

def ColouredTurn {m : ℕ} (R : RawOrientedPointedMap m)
    (a b : Bool × Fin (2 * m)) : Prop :=
  b.1 = !a.1 ∧ TurnDistance R b.1 a.2 b.2

theorem colouredBlocks_head {D : Type*} (white : Bool)
    (f : D → List (Bool × D)) (cs : List D) (d : D) :
    ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)])) ++ [(white, d)]).head? =
      ((cs ++ [d]).head?).map (white, ·) := by
  cases cs <;> simp

theorem colouredBlocks_chain {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (f : Fin (2 * m) → List (Bool × Fin (2 * m)))
    (cs : List (Fin (2 * m))) (d : Fin (2 * m))
    (h : (cs ++ [d]).IsChain (TurnDistance R white))
    (hf : ∀ e ∈ cs, ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredTurn R)) :
    ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)])) ++ [(white, d)]).IsChain
      (ColouredTurn R) := by
  induction cs with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.append_assoc]
    apply (hf e List.mem_cons_self).append
      (ih h.tail (fun a ha => hf a (List.mem_cons_of_mem _ ha)))
    intro a ha b hb
    have hh : ((white, e) :: (f e ++ [(!white, e)])).getLast? = some (!white, e) := by
      rw [← List.cons_append, List.getLast?_append]
      rfl
    rw [hh] at ha
    have he : a = (!white, e) := (Option.some.inj ha).symm
    obtain ⟨c, hc, hbc⟩ := Option.mem_map.mp
      (show b ∈ (((es ++ [d]).head?).map (white, ·)) from
        colouredBlocks_head white f es d ▸ hb)
    subst a
    subst b
    exact ⟨(Bool.not_not white).symm, h.rel_head? hc⟩

theorem colouredDarts_chain {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    ((if root then [] else [(!white, d)]) ++
      (colouredDarts R k root white d ++ [(white, d)])).IsChain (ColouredTurn R) := by
  induction k generalizing root white d with
  | zero =>
    cases root
    · change [(!white, d), (white, d)].IsChain (ColouredTurn R)
      apply List.isChain_pair.mpr
      refine ⟨(Bool.not_not white).symm, ?_⟩
      cases white <;> simp [TurnDistance]
    · simp [colouredDarts]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let f := colouredDarts R k false (!white)
    have hturn := rawMobileChildren_turns R root white d hd
    have hcs : (cs ++ [d]).IsChain (TurnDistance R white) := by
      rw [List.append_assoc] at hturn
      exact hturn.right_of_append
    have hf (e : Fin (2 * m)) (he : e ∈ cs) :
        ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredTurn R) := by
      have he' := ((rawMobileChildren_spec R root white d hd).2 e |>.mp he).1
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, Bool.not_not, f]
        using ih false (!white) e he'
    have hc := colouredBlocks_chain R white f cs d hcs hf
    cases root
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hturn
      change ((!white, d) :: ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)]))
          ++ [(white, d)])).IsChain (ColouredTurn R)
      apply hc.cons
      intro b hb
      rw [colouredBlocks_head] at hb
      obtain ⟨c, hc, rfl⟩ := Option.mem_map.mp hb
      exact ⟨(Bool.not_not white).symm, hturn.rel_head? hc⟩
    · exact hc

theorem rawCornerDistance_zero {m : ℕ} (R : RawOrientedPointedMap m) (hm : 0 < m) :
    rawCornerDistance R 0 = rawDistance R (rawRootSource R) := by
  have h := rawRootContour_head R hm
  rw [List.head?_eq_getElem?] at h
  unfold rawCornerDistance
  rw [Nat.mul_zero, h]
  rfl

theorem rawCornerDistance_succ {m : ℕ} (R : RawOrientedPointedMap m)
    (j : ℕ) (hj : j < m) :
    rawCornerDistance R (j + 1) ≥ rawCornerDistance R j - 1 := by
  let d := rawRootSource R
  let L := colouredDarts R m true true d ++ [(true, d)]
  let D := (rawMobileData R).contourDarts
  have hmap : L.map Prod.snd = D ++ [d] := by
    simp only [L, List.map_append, colouredDarts_map, List.map_singleton, D, rawMobileData, d]
  have hlen : L.length = 2 * m + 1 := by
    rw [← List.length_map Prod.snd, hmap, List.length_append, rawContourDarts_length]
    rfl
  have hchain : L.IsChain (ColouredTurn R) :=
    colouredDarts_chain R m true true d (rawRootSource_isDescent R)
  have hhead : (L.head?).map Prod.fst = some true := by
    have hh (k : ℕ) :
        ((colouredDarts R k true true d ++ [(true, d)]).head?).map Prod.fst =
          some true := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [colouredDarts, colouredBlocks_head]
        cases rawMobileChildren R true true d <;> rfl
    exact hh m
  have hcol (i : ℕ) (hi : i < L.length) : L[i].1 = (i % 2 == 0) := by
    induction i with
    | zero =>
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
      simpa using hhead
    | succ i ih =>
      have ht := (List.isChain_iff_getElem.mp hchain i hi).1
      change L[i + 1].1 = !L[i].1 at ht
      rw [ht, ih (by omega)]
      have hpar : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hpar with he | he
      · rw [he, show (i + 1) % 2 = 1 by omega]
        rfl
      · rw [he, show (i + 1) % 2 = 0 by omega]
        rfl
  have hdist (i : ℕ) (hi : i ≤ m) : rawCornerDistance R i =
      rawDistance R (L[2 * i]'(by omega)).2 := by
    have he := congrArg (fun l : List (Fin (2 * m)) => l[2 * i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : 2 * i < L.length)] at he
    change rawDistance R (D[2 * i]?.getD d) = _
    apply congrArg (rawDistance R)
    by_cases hlt : 2 * i < D.length
    · rw [List.getElem?_append_left hlt] at he
      rw [← he]
      rfl
    · have hD : D.length = 2 * m := rawContourDarts_length R
      rw [List.getElem?_append_right (by omega), show 2 * i - D.length = 0 by omega] at he
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (Option.some.inj he).symm
  rw [hdist j (by omega), hdist (j + 1) (by omega)]
  have h₁ := (List.isChain_iff_getElem.mp hchain (2 * j) (by omega)).2
  have h₂ := (List.isChain_iff_getElem.mp hchain (2 * j + 1) (by omega)).2
  change TurnDistance R L[2 * j + 1].1 L[2 * j].2 L[2 * j + 1].2 at h₁
  change TurnDistance R L[2 * j + 1 + 1].1 L[2 * j + 1].2 L[2 * j + 1 + 1].2 at h₂
  rw [hcol, show (2 * j + 1) % 2 = 1 by omega] at h₁
  rw [hcol, show (2 * j + 1 + 1) % 2 = 0 by omega] at h₂
  change rawDistance R L[2 * j + 1].2 ≥ rawDistance R L[2 * j].2 - 1 at h₁
  change rawDistance R L[2 * j + 1 + 1].2 = rawDistance R L[2 * j + 1].2 at h₂
  have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
  rw [getElem_congr_idx hidx, h₂]
  exact h₁

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxDFSLabels.
/-!
# Recovering child bounds from the DFS labels

Consecutive child subtrees give adjacent DFS blocks. The last-child identity
makes the label at the end of each block equal to its first label.
-/

open BGW.PlaneTree

namespace GrowthFragmentationMartingales.P61.Mobile

theorem rightmost_label_of_last {t : PlaneTree} (f : t.Vertex → ℤ)
    (hlast : ∀ (u : t.Vertex) (h : 0 < outdegree u),
      f (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = f u)
    (u : t.Vertex) :
    f ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ = f u := by
  let s := subtree u
  have hsub : subtree u = s := rfl
  clear_value s
  induction s generalizing u with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil =>
      have hc : rightmostLeafAddress (subtree u) = [] := by rw [hsub]; rfl
      exact congrArg f (Subtype.ext (by simp [hc]))
    | append_singleton ts s =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, hsub]
      let c := childVertex u ⟨outdegree u - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      have hc : c.1 = u.1 ++ [ts.length] := by change _ ++ [outdegree u - 1] = _; simp [hd]
      have hfr := fringe_subtree c
      rw [hc, fringe?_append, fringe_subtree, hsub, Option.bind_some, fringe?_node_cons] at hfr
      have hs : subtree c = s := by simpa using (Option.some.inj (by simpa using hfr)).symm
      refine (congrArg f (Subtype.ext ?_)).trans
        ((ih s (by simp) c hs).trans (hlast u (by omega)))
      change u.1 ++ rightmostLeafAddress (subtree u) =
        c.1 ++ rightmostLeafAddress (subtree c)
      rw [hsub, rightmostLeafAddress_node, hc, hs, List.append_assoc]
      rfl

def addressLabelOf {t : PlaneTree} (f : t.Vertex → ℤ) (a : List ℕ) : ℤ := by
  classical
  exact if h : t.IsVertex a then f ⟨a, h⟩ else 0

theorem addressLabelOf_vertex {t : PlaneTree} (f : t.Vertex → ℤ) (u : t.Vertex) :
    addressLabelOf f u.1 = f u := dite_eq_left u.2

theorem dfs_child_bounds {t : PlaneTree} (f : t.Vertex → ℤ)
    (hchain : t.vertices.IsChain (fun a b => addressLabelOf f b ≥ addressLabelOf f a - 1))
    (hlast : ∀ (u : t.Vertex) (h : 0 < outdegree u),
      f (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = f u)
    (u : t.Vertex) :
    (∀ h : 0 < outdegree u, f (childVertex u ⟨0, h⟩) ≥ f u - 1) ∧
    (∀ (i : ℕ) (hi : i + 1 < outdegree u),
      f (childVertex u ⟨i + 1, hi⟩) ≥ f (childVertex u ⟨i, by omega⟩) - 1) := by
  classical
  let g := addressLabelOf f
  let j := t.dfsEquiv.symm u
  have hj : t.vertices[j.1]? = some u.1 := by rw [getElem?_vertices_dfsEquiv,
    Equiv.apply_symm_apply]
  obtain ⟨ts, ht⟩ : ∃ ts, subtree u = node ts := by cases subtree u; exact ⟨_, rfl⟩
  have hd : outdegree u = ts.length := by simp [outdegree, ht]
  let block (i : ℕ) (s : PlaneTree) := s.vertices.map ((u.1 ++ [i]) ++ ·)
  let blocks := [u.1] :: ts.mapIdx block
  have hflatten : ((node ts).vertices.map (u.1 ++ ·)) = blocks.flatten := by
    simp only [vertices_node, blocks, List.map_cons, List.append_nil, List.map_flatten,
      List.flatten_cons, List.singleton_append]
    congr 1
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, block,
      Function.comp_def, List.append_assoc, List.singleton_append]
  have hb (i : ℕ) (hi : i < ts.length) :
      blocks[i + 1]'(by simpa [blocks] using hi) = block i ts[i] := by
    simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx]
  have hhead (i : ℕ) (hi : i < ts.length) :
      (block i ts[i]).head? = some (u.1 ++ [i]) := by
    have h (s : PlaneTree) : s.vertices.head? = some [] := by cases s; simp
    simp [block, List.head?_map, h]
  have hlast' (i : ℕ) (hi : i < ts.length) :
      (block i ts[i]).getLast? = some ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) := by
    simp [block, List.getLast?_map, vertices_last_rightmostLeaf]
  have hchild (i : ℕ) (hi : i < ts.length) :
      g (u.1 ++ [i]) = f (childVertex u ⟨i, by omega⟩) :=
    addressLabelOf_vertex f (childVertex u ⟨i, by omega⟩)
  have hend (i : ℕ) (hi : i < ts.length) :
      g ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) =
        f (childVertex u ⟨i, by omega⟩) := by
    let c := childVertex u ⟨i, by omega⟩
    have hc := fringe_subtree c
    change t.fringe? (u.1 ++ [i]) = _ at hc
    rw [fringe?_append, fringe_subtree, ht, Option.bind_some, fringe?_node_cons,
      List.getElem?_eq_getElem hi] at hc
    change g (c.1 ++ rightmostLeafAddress ts[i]) = f c
    rw [Option.some.inj hc]
    exact (addressLabelOf_vertex f ⟨_, isVertex_rightmostLeaf c⟩).trans
      (rightmost_label_of_last f hlast c)
  have hne : [] ∉ blocks := by
    intro he
    rcases List.mem_cons.mp he with h | h
    · simp at h
    · obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp h
      have hh := hhead i hi
      rw [heq] at hh
      simp at hh
  have hh := hchain.drop j.1
  obtain ⟨r, hr⟩ := vertices_fringe_prefix hj ((fringe_subtree u).trans (congrArg some ht))
  change _ = t.vertices.drop j.1 at hr
  rw [← hr, hflatten] at hh
  have h := (List.isChain_flatten hne).mp hh.left_of_append |>.2
  have hstep := List.isChain_iff_getElem.mp h
  constructor
  · intro hpos
    have hi : 0 < ts.length := by omega
    have hh := hstep 0 (by simpa [blocks] using hi) u.1 (by simp [blocks])
      (u.1 ++ [0]) (by rw [hb 0 hi, hhead 0 hi]; rfl)
    change g (u.1 ++ [0]) ≥ g u.1 - 1 at hh
    rw [hchild 0 hi, show g u.1 = f u from addressLabelOf_vertex f u] at hh
    exact hh
  · intro i hi
    have h₀ : i < ts.length := by omega
    have h₁ : i + 1 < ts.length := by omega
    have hh := hstep (i + 1) (by simpa [blocks] using h₁)
      ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) (by rw [hb i h₀, hlast' i h₀]; rfl)
      (u.1 ++ [i + 1]) (by rw [hb (i + 1) h₁, hhead (i + 1) h₁]; rfl)
    change g (u.1 ++ [i + 1]) ≥ g ((u.1 ++ [i]) ++ rightmostLeafAddress ts[i]) - 1 at hh
    rwa [hchild (i + 1) h₁, hend i h₀] at hh

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxFaceAddresses.
/-!
# Black contour addresses after JS expansion

The black corner between two white visits corresponds to the parent of the next
DFS vertex. Thus that black vertex occurs once for each of its original children.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven jsExpandPair)

namespace GrowthFragmentationMartingales.P61.Mobile

def dfsParentAddresses (t : PlaneTree) : List (List ℕ) :=
  t.vertices.tail.map List.dropLast

theorem dfsParentAddresses_node (ts : List PlaneTree) :
    dfsParentAddresses (node ts) =
      (ts.mapIdx (fun i s => [] :: (dfsParentAddresses s).map (i :: ·))).flatten := by
  unfold dfsParentAddresses
  rw [vertices_node, List.tail_cons, List.map_flatten, map_mapIdx_apply]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have ht : i < ts.length := by simpa using hi
  simp only [List.getElem_mapIdx]
  generalize ts[i] = s
  cases s with
  | node ss =>
    rw [vertices_node, List.tail_cons, List.map_cons, List.map_cons]
    congr 1
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro a ha
    rw [List.dropLast_cons_of_ne_nil]
    intro he
    subst a
    have hnd := nodup_vertices (node ss)
    rw [vertices_node] at hnd
    exact hnd.notMem ha

theorem blackAddresses_cons (s : PlaneTree) (ss : List PlaneTree) :
    blackAddresses (node (s :: ss)) =
      (whiteAddresses s).map (0 :: ·) ++ (blackAddresses (node ss)).map shiftFirst := by
  rw [blackAddresses_node, blackAddresses_node]
  simp only [List.mapIdx_cons, List.flatten_cons, List.map_flatten]
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, Function.comp_def, shiftFirst]

theorem whiteAddresses_map_odd (ts : List PlaneTree) :
    (whiteAddresses (node ts)).map (jsOddAddress (node ts)) =
      (ts.mapIdx (fun i s =>
        [] :: ((blackAddresses s).map (jsEvenAddress s)).map (i :: ·))).flatten ++ [[]] := by
  rw [whiteAddresses_node, List.map_cons, List.map_flatten, jsOddAddress_node_nil,
    map_mapIdx_apply, flatten_cons_blocks]
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hit : i < ts.length := by simpa using hi
  simp only [List.getElem_mapIdx, List.map_append, List.map_singleton, jsOddAddress_node_nil,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [jsOddAddress_node_cons, List.getElem?_eq_getElem hit]

theorem blackAddresses_expand_owners (t : PlaneTree) :
    (blackAddresses (jsExpandEven t)).map (jsEvenAddress (jsExpandEven t)) =
      dfsParentAddresses t := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts r =>
      let S := node (ts.map jsExpandEven)
      let U := jsExpandEven r
      have hS : S.rootDegree = ts.length := by simp [S, PlaneTree.rootDegree]
      have hex : jsExpandEven (node (ts ++ [r])) = node (S :: U.children) := by
        simp [jsExpandEven, jsExpandPair, List.map_map, Function.comp_def, S, U]
      rw [hex, blackAddresses_cons, List.map_append, List.map_map, List.map_map]
      have hfirst : (whiteAddresses S).map (jsEvenAddress (node (S :: U.children)) ∘ (0 :: ·))
          = (whiteAddresses S).map (jsOddAddress S) := by
        apply List.map_congr_left
        intro a _
        rw [Function.comp_apply, jsEvenAddress_node_cons]
        rfl
      have htail :
          (blackAddresses (node U.children)).map
            (jsEvenAddress (node (S :: U.children)) ∘ shiftFirst) =
          ((blackAddresses U).map (jsEvenAddress U)).map (ts.length :: ·) := by
        rw [List.map_map]
        have h := List.map_congr_left (l := blackAddresses (node U.children))
          (f := jsEvenAddress (node (S :: U.children)) ∘ shiftFirst)
          (g := (ts.length :: ·) ∘ jsEvenAddress (node U.children)) (fun a _ => by
            simp only [Function.comp_apply, jsEvenAddress_shiftFirst, hS])
        rw [h, node_children]
      rw [hfirst, htail, ih r (by simp), dfsParentAddresses_node, List.mapIdx_concat,
        List.flatten_append, List.flatten_singleton]
      unfold S
      rw [whiteAddresses_map_odd, List.append_assoc, List.singleton_append]
      congr 1
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro i hi hj
      have hi' : i < ts.length := by simpa using hi
      simp only [List.getElem_mapIdx, List.getElem_map,
        ih ts[i] (List.mem_append_left _ (List.getElem_mem hi'))]

theorem getElem?_blackAddresses (t : PlaneTree) (j : ℕ) :
    (blackAddresses t)[j]? = t.vertexContour[2 * j + 1]? := by
  let p := fun a : List ℕ => a.length % 2 == 1
  have h : (t.vertexContour.tail.filter p)[j]? = t.vertexContour.tail[2 * j]? := by
    apply getElem?_filter_alternate
    intro i hi
    have hi' : i + 1 < t.vertexContour.length := by simp only [List.length_tail] at hi; omega
    have he : t.vertexContour.tail[i]'hi = t.vertexContour[i + 1]'hi' := by
      exact List.getElem_tail hi
    rw [he]
    simp only [p, vertexContour_parity t (i + 1) hi']
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he' | he'
    · rw [he', show (i + 1) % 2 = 1 by omega]
      rfl
    · rw [he', show (i + 1) % 2 = 0 by omega]
      rfl
  have he := head?_vertexContour t
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp he
  unfold blackAddresses
  rw [hl] at h ⊢
  simpa [p] using h

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxFaceDegree.
/-!
# Counting ascending darts in a face

The change in distance sums to zero on a face cycle, and each edge step changes
distance by one. Thus the ascending darts count half the degree.
-/

open scoped BigOperators

namespace GrowthFragmentationMartingales.P61.Mobile

theorem face_card_twice_ascents {m : ℕ} (R : RawOrientedPointedMap m)
    (f : OrbitClass (facePerm R.rotation)) :
    Nat.card {d // orbit (facePerm R.rotation) d = f} =
      2 * Nat.card {d // orbit (facePerm R.rotation) d = f ∧ isDescent R d = false} := by
  classical
  let q := facePerm R.rotation
  let F := {d // orbit q d = f}
  have hq (d : Fin (2 * m)) : orbit q (q d) = orbit q d :=
    Quotient.sound ((Equiv.Perm.SameCycle.refl q d).pow_left (n := 1))
  let e : F ≃ F :=
    { toFun := fun d => ⟨q d.1, (hq d.1).trans d.2⟩
      invFun := fun d => ⟨q.symm d.1, by
        have he := hq (q.symm d.1)
        rw [Equiv.apply_symm_apply] at he
        exact he.symm.trans d.2⟩
      left_inv := fun d => Subtype.ext (q.symm_apply_apply d.1)
      right_inv := fun d => Subtype.ext (q.apply_symm_apply d.1) }
  let z (d : F) := rawDistance R d.1
  let p (d : F) : Prop := isDescent R d.1 = false
  let : DecidablePred p := fun d => inferInstanceAs (Decidable (isDescent R d.1 = false))
  have hstep (d : F) : z (e d) - z d = if p d then (1 : ℤ) else -1 := by
    have ht : z (e d) = rawDistance R (R.rotation.edge d.1) := by
      change rawDistance R (R.rotation.vertex (R.rotation.edge d.1)) = _
      simpa only [Equiv.symm_apply_apply] using
        (rawDistance_symm_vertex R (R.rotation.vertex (R.rotation.edge d.1))).symm
    rcases mapDistance_step R d.1 with h | h
    · have hd : isDescent R d.1 = true := decide_eq_true h
      have hnp : ¬ p d := by simp [p, hd]
      rw [ht, ite_eq_right hnp]
      change _ - rawDistance R d.1 = _
      omega
    · have hd : isDescent R d.1 = false := decide_eq_false (by omega)
      have hp : p d := hd
      rw [ht, ite_eq_left hp]
      change _ - rawDistance R d.1 = _
      omega
  have hz : ∑ d : F, (if p d then (1 : ℤ) else -1) = 0 := by
    simp only [← hstep, Finset.sum_sub_distrib, Equiv.sum_comp e z, sub_self]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at hz
  simp only [nsmul_eq_mul, mul_one, mul_neg, ← sub_eq_add_neg] at hz
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := p)
  let E : {d : F // p d} ≃ {d // orbit q d = f ∧ isDescent R d = false} :=
    { toFun := fun d => ⟨d.1.1, d.1.2, d.2⟩
      invFun := fun d => ⟨⟨d.1, d.2.1⟩, d.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card F = 2 * Nat.card {d // orbit q d = f ∧ isDescent R d = false}
  have hA : Nat.card {d : F // p d} = (Finset.univ.filter p).card :=
    Nat.card_eq_fintype_card.trans (Fintype.card_subtype p)
  rw [Finset.card_univ] at hc
  let A := (Finset.univ : Finset F).filter p
  let B := (Finset.univ : Finset F).filter fun d => ¬ p d
  have hbal : (A.card : ℤ) - (B.card : ℤ) = 0 := hz
  have hc' : A.card + B.card = Fintype.card F := hc
  have hb : Fintype.card F = 2 * A.card := by omega
  exact Nat.card_eq_fintype_card.trans
    (hb.trans (congrArg (2 * ·) (hA.symm.trans (Nat.card_congr E))))

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxForwardFaces.
/-!
# Faces of the inserted map

A black contour corner is indexed by a nonroot child in DFS order. Its face
depends exactly on the parent of that child.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven jsCollapseEven_jsExpandEven)

namespace GrowthFragmentationMartingales.P61.Mobile

theorem rawForward_isDescent_source {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    isDescent (bdgjsRawMap hn T ε) (sourceDart i) = true := by
  apply decide_eq_true
  rw [show (bdgjsRawMap hn T ε).rotation.edge (sourceDart i) = targetDart i from paired_source i,
    rawDistance_forward, rawDistance_forward]
  have h := endpointLabel_dartStep hn T i
  omega

theorem rawForward_isDescent_target {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    isDescent (bdgjsRawMap hn T ε) (targetDart i) = false := by
  rw [← show (bdgjsRawMap hn T ε).rotation.edge (sourceDart i) = _ from paired_source i,
    isDescent_edge, rawForward_isDescent_source]
  rfl

def nextDFSVertex {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : T.1.tree.Vertex :=
  T.1.tree.dfsEquiv ⟨i.1 + 1, by have hi := i.2; have hs := T.2.1; omega⟩

theorem nextDFSVertex_ne_root {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : (nextDFSVertex T i).1 ≠ [] := by
  intro h
  have he := T.1.tree.dfsEquiv.injective (Subtype.ext
    (h.trans (dfsEquiv_zero_val T.1.tree).symm))
  exact Nat.succ_ne_zero i.1 (congrArg Fin.val he)

def childAtDFS {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    Σ u : InternalVertex T.1.tree, Fin (outdegree u.1) := by
  let v := nextDFSVertex T i
  let a := v.1.dropLast
  let k := v.1.getLast (nextDFSVertex_ne_root T i)
  have hv : a ++ [k] = v.1 := List.dropLast_append_getLast _
  have ha : T.1.tree.IsVertex a := by
    obtain ⟨_, h, _⟩ := (isVertex_append_iff T.1.tree a [k]).mp (hv ▸ v.2)
    exact ⟨_, h⟩
  let u : T.1.tree.Vertex := ⟨a, ha⟩
  have hk : k < outdegree u :=
    (isVertex_append_singleton_iff (fringe_subtree u) k).mp (hv ▸ v.2)
  exact ⟨⟨u, by omega⟩, ⟨k, hk⟩⟩

theorem childAtDFS_child {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    childVertex (childAtDFS T i).1.1 (childAtDFS T i).2 = nextDFSVertex T i :=
  Subtype.ext (List.dropLast_append_getLast (nextDFSVertex_ne_root T i))

theorem childAtDFS_parent {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    (childAtDFS T i).1.1.1 = (nextDFSVertex T i).1.dropLast := rfl

def dfsChildEquiv {n K : ℕ} (T : LabelledMobileCell n K) :
    Fin (n - 1) ≃ Σ u : InternalVertex T.1.tree, Fin (outdegree u.1) :=
  Equiv.ofBijective (childAtDFS T) (by
    constructor
    · intro i j h
      have he : nextDFSVertex T i = nextDFSVertex T j := by
        rw [← childAtDFS_child, ← childAtDFS_child, h]
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val (T.1.tree.dfsEquiv.injective he)))
    · rintro ⟨u, k⟩
      let v := childVertex u.1 k
      let j := T.1.tree.dfsEquiv.symm v
      have hj : 0 < j.1 := by
        by_contra! h
        have he : j = ⟨0, T.1.tree.size_pos⟩ := by
          apply Fin.ext
          change j.1 = 0
          omega
        have hev : T.1.tree.dfsEquiv j = v := Equiv.apply_symm_apply _ _
        have hv : v.1 = [] := by
          rw [← hev, he, dfsEquiv_zero_val]
        change u.1.1 ++ [k.1] = [] at hv
        simp at hv
      let i : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; have := T.2.1; omega⟩
      have hnext : nextDFSVertex T i = v := by
        unfold nextDFSVertex
        rw [show (⟨i.1 + 1, _⟩ : Fin T.1.tree.size) = j from Fin.ext (by dsimp [i]; omega),
          Equiv.apply_symm_apply]
      have hu : (childAtDFS T i).1 = u := by
        apply Subtype.ext
        apply Subtype.ext
        rw [childAtDFS_parent, hnext]
        change (u.1.1 ++ [k.1]).dropLast = u.1.1
        simp
      refine ⟨i, Sigma.ext hu ?_⟩
      have he := congrArg Subtype.val ((childAtDFS_child T i).trans hnext)
      change (childAtDFS T i).1.1.1 ++ [(childAtDFS T i).2.1] = u.1.1 ++ [k.1] at he
      have hk := (List.append_singleton_inj.mp he).2
      exact (Fin.heq_ext_iff (congrArg (fun w : InternalVertex T.1.tree => outdegree w.1) hu)).2
        hk)

theorem firstChild_DFS {t : PlaneTree} (u : InternalVertex t) :
    t.vertices[(t.dfsEquiv.symm u.1).1 + 1]? = some (u.1.1 ++ [0]) := by
  let j := t.dfsEquiv.symm u.1
  have hj : t.vertices[j.1]? = some u.1.1 := by
    rw [getElem?_vertices_dfsEquiv, Equiv.apply_symm_apply]
  have hb : (subtree u.1).vertices[1]? = some [0] := by
    cases he : subtree u.1 with
    | node cs =>
      have ht := u.2
      change 0 < (subtree u.1).rootDegree at ht
      rw [he] at ht
      cases cs with
      | nil => contradiction
      | cons c cs => cases c; simp
  obtain ⟨rest, h⟩ := vertices_fringe_prefix hj (fringe_subtree u.1)
  change ((subtree u.1).vertices.map (u.1.1 ++ ·)) ++ rest = t.vertices.drop j.1 at h
  have hbound : 1 < ((subtree u.1).vertices.map (u.1.1 ++ ·)).length := by
    simpa using (List.getElem?_eq_some_iff.mp hb).1
  have he := congrArg (fun l : List (List ℕ) => l[1]?) h
  rw [List.getElem?_append_left hbound, List.getElem?_map, hb, List.getElem?_drop] at he
  simpa only [Option.map_some, Nat.add_comm] using he.symm

def firstChildCorner {n K : ℕ} (T : LabelledMobileCell n K)
    (u : InternalVertex T.1.tree) : Fin (n - 1) :=
  ⟨(T.1.tree.dfsEquiv.symm u.1).1, by
    have h := internalSource_bound T.1 u
    have hs := T.2.1
    omega⟩

theorem childAtDFS_first {n K : ℕ} (T : LabelledMobileCell n K)
    (u : InternalVertex T.1.tree) : (childAtDFS T (firstChildCorner T u)).1 = u := by
  apply Subtype.ext
  apply Subtype.ext
  rw [childAtDFS_parent]
  have h := firstChild_DFS u
  change T.1.tree.vertices[(firstChildCorner T u).1 + 1]? = _ at h
  have hh := getElem?_vertices_dfsEquiv T.1.tree
    ⟨(firstChildCorner T u).1 + 1, by have := (firstChildCorner T u).2; have := T.2.1; omega⟩
  rw [h] at hh
  change some (u.1.1 ++ [0]) = some (nextDFSVertex T (firstChildCorner T u)).1 at hh
  rw [← Option.some.inj hh]
  simp

theorem blackCorner_owner {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    jsEvenAddress (jsExpandEven T.1.tree) (expandedBlackCorner T i).1.1 =
      (childAtDFS T i).1.1.1 := by
  let t := T.1.tree
  have hs : t.size = n := T.2.1
  have h := congrArg (fun l : List (List ℕ) => l[i.1]?) (blackAddresses_expand_owners t)
  rw [List.getElem?_map, getElem?_blackAddresses,
    List.getElem?_eq_getElem (blackCorner_bound T i), Option.map_some,
    dfsParentAddresses, List.getElem?_map, ← List.drop_one, List.getElem?_drop,
    Nat.add_comm 1, getElem?_vertices_dfsEquiv t
      ⟨i.1 + 1, by have := i.2; omega⟩, Option.map_some] at h
  exact Option.some.inj h

theorem forwardFace_eq_iff_parent {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i j : Fin (n - 1)) :
    orbit (facePerm (bdgjsRawMap hn T ε).rotation) (targetDart i) =
      orbit (facePerm (bdgjsRawMap hn T ε).rotation) (targetDart j) ↔
      (childAtDFS T i).1 = (childAtDFS T j).1 := by
  let q := facePerm (bdgjsRawMap hn T ε).rotation
  rw [face_orbit_iff_iterate_of_firstReturn q (previousBlackVisit T)
    (firstReturn_of_contourGap hn T rfl (firstReturn_contourGap hn T)) i j,
    previousBlackVisit_orbits hn T]
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    rw [← blackCorner_owner, ← blackCorner_owner, h]
  · intro h
    apply Subtype.ext
    apply (jsVertexMap_bijective _).1
    apply Subtype.ext
    change jsEvenAddress _ (expandedBlackCorner T i).1.1 =
      jsEvenAddress _ (expandedBlackCorner T j).1.1
    rw [blackCorner_owner, blackCorner_owner, h]

theorem forwardFaces_degrees {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    let R := bdgjsRawMap hn T ε
    ∃ f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation),
      (∀ u, f u = orbit (facePerm R.rotation) (targetDart (firstChildCorner T u))) ∧
      (∀ u, Nat.card {d // orbit (facePerm R.rotation) d = f u} = 2 * outdegree u.1) := by
  let R := bdgjsRawMap hn T ε
  let q := facePerm R.rotation
  let g (i : Fin (n - 1)) := orbit q (targetDart i)
  have hg := forwardFace_eq_iff_parent hn T ε
  let f : InternalVertex T.1.tree ≃ OrbitClass q :=
    Equiv.ofBijective (fun u => g (firstChildCorner T u)) (by
      constructor
      · intro u v h
        simpa only [childAtDFS_first] using (hg _ _).mp h
      · intro a
        obtain ⟨i, hi⟩ := face_has_targetDart hn T a
        refine ⟨(childAtDFS T i).1, ?_⟩
        exact ((hg _ _).mpr (childAtDFS_first T _)).trans hi)
  refine ⟨f, fun _ => rfl, ?_⟩
  intro u
  rw [face_card_twice_ascents R]
  let a := f u
  let E : {i : Fin (n - 1) // g i = a} ≃
      {d // orbit q d = a ∧ isDescent R d = false} :=
    Equiv.ofBijective (fun i => ⟨targetDart i.1, i.2, rawForward_isDescent_target hn T ε i.1⟩)
      ⟨fun i j h => Subtype.ext (targetDart_injective _ (congrArg Subtype.val h)), by
        rintro ⟨d, hd, ha⟩
        obtain ⟨i, rfl | rfl⟩ := source_or_target d
        · rw [rawForward_isDescent_source hn T ε] at ha
          cases ha
        · exact ⟨⟨i, hd⟩, rfl⟩⟩
  let J : Fin (outdegree u.1) ≃ {i : Fin (n - 1) // g i = a} :=
    Equiv.ofBijective (fun j => ⟨(dfsChildEquiv T).symm ⟨u, j⟩, by
      apply (hg _ _).mpr
      change (dfsChildEquiv T ((dfsChildEquiv T).symm ⟨u, j⟩)).1 =
        (childAtDFS T (firstChildCorner T u)).1
      rw [Equiv.apply_symm_apply, childAtDFS_first]⟩) (by
        constructor
        · intro j k h
          have hidx := congrArg (fun x : {i : Fin (n - 1) // g i = a} => x.1) h
          have hh := (dfsChildEquiv T).symm.injective hidx
          exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
        · rintro ⟨i, hi⟩
          have hu : (dfsChildEquiv T i).1 = u :=
            ((hg _ _).mp hi).trans (childAtDFS_first T u)
          rcases he : (dfsChildEquiv T i) with ⟨v, j⟩
          rw [he] at hu
          change v = u at hu
          subst v
          refine ⟨j, Subtype.ext ?_⟩
          apply (dfsChildEquiv T).injective
          rw [Equiv.apply_symm_apply]
          exact he.symm)
  rw [← Nat.card_congr E, ← Nat.card_congr J, Nat.card_fin]

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxTurnOrder.
/-!
# First returns around an incidence

The order of incident darts is the first-return order of the vertex rotation at
white endpoints and the reversed face rotation at black endpoints.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem selectedTurn_iff_powers {D : Type*} (q : Equiv.Perm D) (keep : D → Bool)
    (a b : D) : SelectedTurn q keep a b ↔
      ∃ k : ℕ, 0 < k ∧ (q ^ k) a = b ∧
        ∀ r : ℕ, 0 < r → r < k → keep ((q ^ r) a) = false := by
  let X (l : List D) := a :: (l ++ [b])
  have hpow (l : List D) (hc : (X l).IsChain (fun x y => q x = y))
      (i : ℕ) (hi : i < (X l).length) : (X l)[i] = (q ^ i) a := by
    induction i with
    | zero => simp [X]
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
      exact (List.isChain_iff_getElem.mp hc i hi).symm
  constructor
  · rintro ⟨l, hc, hm⟩
    let k := l.length + 1
    have hlen : (X l).length = k + 1 := by simp [X, k, Nat.add_comm]
    have hk : (X l)[k]'(by omega) = b := by
      simp [X, k, List.getElem_append_right (Nat.le_refl l.length)]
    refine ⟨k, by omega, (hpow l hc k (by omega)).symm.trans hk, ?_⟩
    intro r hr hlt
    rw [← hpow l hc r (by omega)]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hi : i < l.length := by omega
    change keep ((l ++ [b])[i]'(by simp; omega)) = false
    rw [List.getElem_append_left hi]
    exact hm _ (List.getElem_mem hi)
  · rintro ⟨k, hk, hb, hprev⟩
    let f (i : ℕ) := (q ^ i) a
    let l := (List.range (k - 1)).map (fun i => f (i + 1))
    refine ⟨l, ?_, ?_⟩
    · have he : X l = (List.range (k + 1)).map f := by
        rw [List.range_succ, List.map_append, List.map_singleton,
          show f k = b from hb]
        have hk' : k - 1 + 1 = k := by omega
        conv_rhs => rw [← hk', List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [X, l, f]
      change (X l).IsChain _
      rw [he]
      apply List.isChain_iff_getElem.mpr
      intro i hi
      simp only [List.getElem_map, List.getElem_range, f, pow_succ', Equiv.Perm.mul_apply]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' := List.mem_range.mp hi
      exact hprev (i + 1) (by omega) (by omega)

theorem selectedTurn_unique {D : Type*} {p : Equiv.Perm D} {keep : D → Bool}
    {a b c : D} (hb : keep b = true) (hc : keep c = true)
    (h₁ : SelectedTurn p keep a b) (h₂ : SelectedTurn p keep a c) : b = c := by
  obtain ⟨j, hj, hbj, hpriorj⟩ := (selectedTurn_iff_powers p keep a b).mp h₁
  obtain ⟨k, hk, hck, hpriork⟩ := (selectedTurn_iff_powers p keep a c).mp h₂
  have he : j = k := by
    rcases lt_trichotomy j k with hlt | h | hlt
    · have hh := hpriork j hj hlt
      rw [hbj, hb] at hh
      cases hh
    · exact h
    · have hh := hpriorj k hk hlt
      rw [hck, hc] at hh
      cases hh
  rw [he] at hbj
  exact hbj.symm.trans hck

def IncidenceTurn {m : ℕ} (R : RawOrientedPointedMap m) (white : Bool)
    (a b : Fin (2 * m)) : Prop :=
  if white then SelectedTurn R.rotation.vertex (isDescent R) a b
  else SelectedTurn (facePerm R.rotation).symm (fun e => !isDescent R e)
    (R.rotation.edge a) (R.rotation.edge b)

theorem rawMobileChildren_order {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    ((if root then [] else [d]) ++ rawMobileChildren R root white d ++ [d]).IsChain
      (IncidenceTurn R white) := by
  let A := R.rotation.edge
  let q := facePerm R.rotation
  cases white
  · let keep := fun e => !isDescent R e
    let l := dartCycle q.symm (A d)
    have hAd : isDescent R (A d) = false := by rw [isDescent_edge, hd]; rfl
    have hkeep : keep (A d) = true := by simp [keep, hAd]
    let c := (l.filter keep).map A
    have hhead : ∃ cs, c = d :: cs := by
      unfold c l dartCycle
      rw [List.filter_cons_of_pos hkeep, List.map_cons, R.rotation.edge_involutive]
      exact ⟨_, rfl⟩
    have hraw : rawMobileChildren R root false d = if root then c else c.drop 1 := by
      have hc : c = (l.map A).filter (isDescent R) := by
        rw [List.filter_map]
        have he : keep = isDescent R ∘ A := funext (fun a => (isDescent_edge R a).symm)
        dsimp only [c]
        rw [he]
      rw [hc]
      rfl
    have heq : (if root then [] else [d]) ++ rawMobileChildren R root false d = c := by
      obtain ⟨cs, hcs⟩ := hhead
      cases root <;> simp [hraw, hcs]
    rw [heq]
    have h := selectedTurns_filter q.symm keep (l ++ [A d]) (dartCycle_closed_chain q.symm (A d))
    have hAA (a : Fin (2 * m)) : A (A a) = a := R.rotation.edge_involutive a
    have hm : (((l ++ [A d]).filter keep).map A).IsChain (IncidenceTurn R false) := by
      apply (List.isChain_map A).mpr
      exact h.imp (fun a b hab => by
        change SelectedTurn q.symm keep (A (A a)) (A (A b))
        rwa [hAA, hAA])
    rw [List.filter_append, List.filter_cons_of_pos hkeep, List.filter_nil, List.map_append,
      List.map_singleton, R.rotation.edge_involutive] at hm
    exact hm
  · let l := dartCycle R.rotation.vertex d
    have hhead : ∃ cs, l.filter (isDescent R) = d :: cs := by
      unfold l dartCycle
      rw [List.filter_cons_of_pos hd]
      exact ⟨_, rfl⟩
    have hraw : (if root then [] else [d]) ++ rawMobileChildren R root true d =
        l.filter (isDescent R) := by
      obtain ⟨cs, hcs⟩ := hhead
      cases root
      · change [d] ++ (l.filter (isDescent R)).drop 1 = _
        rw [hcs]
        rfl
      · rfl
    rw [hraw]
    have h := selectedTurns_filter R.rotation.vertex (isDescent R) (l ++ [d])
      (dartCycle_closed_chain R.rotation.vertex d)
    rwa [List.filter_append, List.filter_cons_of_pos hd, List.filter_nil] at h

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContourOrder.
/-!
# First-return order of the inverse contour

The incidence tree bounds the fuel required to traverse every child. Changes of
dart in this complete traversal are precisely the local first returns.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def EnoughFuel {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) : Prop :=
  ∀ {v : InverseVertex R} (p : (inverseGraph R).Walk (inverseEnd R white d) v),
    p.IsPath → (root = true ∨ inverseEnd R (!white) d ∉ p.support) → p.length ≤ k

theorem enoughFuel_root {m : ℕ} (R : RawOrientedPointedMap m) :
    EnoughFuel R m true true (rawRootSource R) := by
  classical
  let : Fintype (InverseVertex R) := Fintype.ofFinite _
  intro v p hp _
  have h := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card, card_inverseVertex R] at h
  omega

theorem childWalk_enoughFuel {m : ℕ} (R : RawOrientedPointedMap m)
    {k : ℕ} {root white : Bool} {d e : Fin (2 * m)} (hd : isDescent R d = true)
    (he : e ∈ rawMobileChildren R root white d) (hf : EnoughFuel R k root white d)
    {v : InverseVertex R} (p : (inverseGraph R).Walk (inverseEnd R (!white) e) v)
    (hp : p.IsPath) (ha : inverseEnd R white e ∉ p.support) : p.length + 1 ≤ k := by
  have hs := ((rawMobileChildren_spec R root white d hd).2 e).mp he
  have ha' : inverseEnd R white d ∉ p.support := by rwa [← hs.2.1]
  have heAdj : (inverseGraph R).Adj (inverseEnd R white d) (inverseEnd R (!white) e) :=
    hs.2.1 ▸ inverseEnd_adj R white e
  let q := p.cons heAdj
  have hq : q.IsPath := hp.cons ha'
  exact hf q hq (hs.2.2.imp_right (fun hn hmem => by
    have hx := (inverseIncidenceGraph_isTree R).isAcyclic.eq_snd_of_adj_start hq
      (inverseEnd_adj R white d) hmem
    rw [show q.snd = inverseEnd R (!white) e from p.snd_cons heAdj] at hx
    exact hn (inverseEnd_eq_both R white hs.1 hd hs.2.1 hx.symm)))

theorem enoughFuel_child {m : ℕ} (R : RawOrientedPointedMap m)
    {k : ℕ} {root white : Bool} {d e : Fin (2 * m)} (hd : isDescent R d = true)
    (he : e ∈ rawMobileChildren R root white d) (hf : EnoughFuel R (k + 1) root white d) :
    EnoughFuel R k false (!white) e := by
  intro v p hp ha
  have h : inverseEnd R white e ∉ p.support := by simpa using ha
  have hl := childWalk_enoughFuel R hd he hf p hp h
  omega

theorem enoughFuel_zero {m : ℕ} (R : RawOrientedPointedMap m)
    {root white : Bool} {d : Fin (2 * m)} (hd : isDescent R d = true)
    (hf : EnoughFuel R 0 root white d) : rawMobileChildren R root white d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  let p : (inverseGraph R).Walk (inverseEnd R (!white) e) (inverseEnd R (!white) e) := .nil
  have ha : inverseEnd R white e ∉ p.support := by
    simpa only [p, SimpleGraph.Walk.support_nil, List.mem_singleton] using
      (inverseEnd_adj R white e).ne
  have := childWalk_enoughFuel R hd he hf p SimpleGraph.Walk.IsPath.nil ha
  omega

def ColouredIncidenceTurn {m : ℕ} (R : RawOrientedPointedMap m)
    (a b : Bool × Fin (2 * m)) : Prop :=
  b.1 = !a.1 ∧ IncidenceTurn R b.1 a.2 b.2

theorem colouredBlocks_order {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) (f : Fin (2 * m) → List (Bool × Fin (2 * m)))
    (cs : List (Fin (2 * m))) (d : Fin (2 * m))
    (h : (cs ++ [d]).IsChain (IncidenceTurn R white))
    (hf : ∀ e ∈ cs, ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredIncidenceTurn R)) :
    ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)])) ++ [(white, d)]).IsChain
      (ColouredIncidenceTurn R) := by
  induction cs with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.append_assoc]
    apply (hf e List.mem_cons_self).append
      (ih h.tail (fun a ha => hf a (List.mem_cons_of_mem _ ha)))
    intro a ha b hb
    have hh : ((white, e) :: (f e ++ [(!white, e)])).getLast? = some (!white, e) := by
      rw [← List.cons_append, List.getLast?_append]
      rfl
    rw [hh] at ha
    have he : a = (!white, e) := (Option.some.inj ha).symm
    obtain ⟨c, hc, hbc⟩ := Option.mem_map.mp
      (show b ∈ (((es ++ [d]).head?).map (white, ·)) from
        colouredBlocks_head white f es d ▸ hb)
    subst a
    subst b
    exact ⟨(Bool.not_not white).symm, h.rel_head? hc⟩

theorem colouredDarts_order_of_fuel {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (hFuel : EnoughFuel R k root white d) :
    ((if root then [] else [(!white, d)]) ++
      (colouredDarts R k root white d ++ [(white, d)])).IsChain (ColouredIncidenceTurn R) := by
  have hturn := rawMobileChildren_order R root white d hd
  induction k generalizing root white d with
  | zero =>
    have hz := enoughFuel_zero R hd hFuel
    cases root
    · change [(!white, d), (white, d)].IsChain (ColouredIncidenceTurn R)
      apply List.isChain_pair.mpr
      refine ⟨(Bool.not_not white).symm, ?_⟩
      rw [hz] at hturn
      exact List.isChain_pair.mp hturn
    · simp [colouredDarts]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let f := colouredDarts R k false (!white)
    have hcs : (cs ++ [d]).IsChain (IncidenceTurn R white) := by
      rw [List.append_assoc] at hturn
      exact hturn.right_of_append
    have hf (e : Fin (2 * m)) (he : e ∈ cs) :
        ((white, e) :: (f e ++ [(!white, e)])).IsChain (ColouredIncidenceTurn R) := by
      have he' := ((rawMobileChildren_spec R root white d hd).2 e |>.mp he).1
      simpa only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, Bool.not_not, f]
        using ih false (!white) e he' (enoughFuel_child R hd he hFuel)
          (rawMobileChildren_order R false (!white) e he')
    have hc := colouredBlocks_order R white f cs d hcs hf
    cases root
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hturn
      change ((!white, d) :: ((cs.flatMap fun e => (white, e) :: (f e ++ [(!white, e)]))
          ++ [(white, d)])).IsChain (ColouredIncidenceTurn R)
      apply hc.cons
      intro b hb
      rw [colouredBlocks_head] at hb
      obtain ⟨c, hc, rfl⟩ := Option.mem_map.mp hb
      exact ⟨(Bool.not_not white).symm, hturn.rel_head? hc⟩
    · exact hc

theorem rawContourDarts_order {m : ℕ} (R : RawOrientedPointedMap m)
    (j : ℕ) (hj : j + 1 < ((rawMobileData R).contourDarts ++ [rawRootSource R]).length) :
    IncidenceTurn R (j % 2 == 1)
      ((rawMobileData R).contourDarts ++ [rawRootSource R])[j]
      ((rawMobileData R).contourDarts ++ [rawRootSource R])[j + 1] := by
  let d := rawRootSource R
  let L := colouredDarts R m true true d ++ [(true, d)]
  let D := (rawMobileData R).contourDarts ++ [d]
  have hmap : L.map Prod.snd = D := by
    simp only [L, List.map_append, colouredDarts_map, List.map_singleton, D, rawMobileData, d]
  have hj' : j + 1 < D.length := hj
  have hlen : L.length = D.length := by rw [← hmap, List.length_map]
  have hchain : L.IsChain (ColouredIncidenceTurn R) :=
    colouredDarts_order_of_fuel R m true true d (rawRootSource_isDescent R) (enoughFuel_root R)
  have hhead : (L.head?).map Prod.fst = some true := by
    have hh (k : ℕ) :
        ((colouredDarts R k true true d ++ [(true, d)]).head?).map Prod.fst =
          some true := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [colouredDarts, colouredBlocks_head]
        cases rawMobileChildren R true true d <;> rfl
    exact hh m
  have hcol (i : ℕ) (hi : i < L.length) : L[i].1 = (i % 2 == 0) := by
    induction i with
    | zero =>
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
      simpa using hhead
    | succ i ih =>
      have ht := (List.isChain_iff_getElem.mp hchain i hi).1
      change L[i + 1].1 = !L[i].1 at ht
      rw [ht, ih (by omega)]
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he | he
      · rw [he, show (i + 1) % 2 = 1 by omega]
        rfl
      · rw [he, show (i + 1) % 2 = 0 by omega]
        rfl
  have hdarts (i : ℕ) (hi : i < D.length) : D[i]'hi = (L[i]'(by omega)).2 := by
    have he := congrArg (fun l : List (Fin (2 * m)) => l[i]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < L.length),
      List.getElem?_eq_getElem hi] at he
    exact (Option.some.inj he).symm
  change IncidenceTurn R _ (D[j]'(by omega)) (D[j + 1]'hj')
  rw [hdarts j (by omega), hdarts (j + 1) hj']
  have ht := (List.isChain_iff_getElem.mp hchain j (by omega)).2
  change IncidenceTurn R (L[j + 1]'(by omega)).1 _ _ at ht
  rw [hcol] at ht
  have hc : ((j + 1) % 2 == 0) = (j % 2 == 1) := by
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with he | he
    · rw [he, show (j + 1) % 2 = 1 by omega]
      rfl
    · rw [he, show (j + 1) % 2 = 0 by omega]
      rfl
  rwa [hc] at ht

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxForwardContour.
/-!
# The contour of the inserted map

The white turn advances to the next visit at that white vertex. The black turn
inverts the previous-black-visit permutation. Their composition advances one
corner of the expanded contour.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def whiteVisitPerm {n K : ℕ} (T : LabelledMobileCell n K) :
    Equiv.Perm (Fin (n - 1)) :=
  Equiv.ofBijective (nextWhiteVisit T) (nextWhiteVisit_bijective T)

def blackVisitPerm {n K : ℕ} (T : LabelledMobileCell n K) :
    Equiv.Perm (Fin (n - 1)) :=
  (whiteVisitPerm T).trans (finRotate (n - 1)).symm

theorem whiteVisitPerm_black_symm {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : whiteVisitPerm T ((blackVisitPerm T).symm i) = finRotate (n - 1) i := by
  change whiteVisitPerm T ((whiteVisitPerm T).symm (finRotate (n - 1) i)) = _
  exact (whiteVisitPerm T).apply_symm_apply _

theorem selectedTurn_reverse {D : Type*} {p : Equiv.Perm D} {keep : D → Bool} {a b : D}
    (h : SelectedTurn p keep a b) : SelectedTurn p.symm keep b a := by
  obtain ⟨l, hc, hl⟩ := h
  refine ⟨l.reverse, ?_, fun x hx => hl x (List.mem_reverse.mp hx)⟩
  have he : (a :: l ++ [b]).reverse = b :: l.reverse ++ [a] := by
    simp [List.reverse_cons, List.reverse_append]
  rw [← he, List.isChain_reverse]
  exact hc.imp (fun a b h => by rw [← h, Equiv.symm_apply_apply])

theorem forwardWhiteTurn {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    IncidenceTurn (bdgjsRawMap hn T ε) true (sourceDart i) (sourceDart (whiteVisitPerm T i)) := by
  let R := bdgjsRawMap hn T ε
  let j := nextWhiteVisit T i
  let l := cornerDarts T j
  let as := (((List.finRange (n - 1)).map (precedingCorner j)).filter
    (fun a => cellSuccessor T a == some j)).map targetDart
  have hl : l = as ++ [sourceDart j] := cornerDarts_eq T j
  have h₀ : l.IsChain (fun a b => R.rotation.vertex a = b) := by
    apply List.isChain_iff_getElem.mpr
    intro k hk
    have hlt : k < as.length := by
      rw [hl, List.length_append, List.length_singleton] at hk
      omega
    have he := congrArg (fun xs : List (Fin (2 * (n - 1))) => xs[k]?) hl
    rw [List.getElem?_eq_getElem (by omega : k < l.length), List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt] at he
    have hmem : l[k]'(by omega) ∈ as := by rw [Option.some.inj he]; exact List.getElem_mem hlt
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    have hs : cellSuccessor T a = some j := by
      have hm : targetDart a ∈ l := ha.symm ▸ List.getElem_mem (by omega : k < l.length)
      have hc := (mem_cornerDarts_iff T j (targetDart a)).mp hm
      rw [cellCorner_target] at hc
      exact hc
    have hmem' : l[k]'(by omega) ∈ cornerDarts T j := List.getElem_mem (by omega : k < l.length)
    change insertedCornerPermutation hn T (l[k]'(by omega)) = l[k + 1]
    rw [← ha, insertedCornerPermutation_withinCorner hn T a j hs, ha,
      cyclicListSuccessor_eq_formPerm _ (cornerDarts_nodup T j) _ hmem']
    exact List.formPerm_apply_lt_getElem l (cornerDarts_nodup T j) k hk
  change SelectedTurn R.rotation.vertex (isDescent R) (sourceDart i) (sourceDart j)
  refine ⟨as, ?_, ?_⟩
  · change (sourceDart i :: as ++ [sourceDart j]).IsChain (fun a b => R.rotation.vertex a = b)
    rw [show sourceDart i :: as ++ [sourceDart j] = sourceDart i :: l from
      congrArg (sourceDart i :: ·) hl.symm]
    apply h₀.cons
    intro b hb
    change l.head? = some b at hb
    have he : R.rotation.vertex (sourceDart i) = cornerHead T j :=
      insertedCornerPermutation_source hn T i
    rw [he, cornerHead]
    change (l.head?).getD (sourceDart j) = b
    rw [hb]
    rfl
  · intro a ha
    obtain ⟨i', _, rfl⟩ := List.mem_map.mp ha
    exact rawForward_isDescent_target hn T ε i'

theorem forwardBlackTurn {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    IncidenceTurn (bdgjsRawMap hn T ε) false (sourceDart i)
      (sourceDart ((blackVisitPerm T).symm i)) := by
  let R := bdgjsRawMap hn T ε
  let q := facePerm R.rotation
  let keep := fun e => !isDescent R e
  let j := (blackVisitPerm T).symm i
  have hj : previousBlackVisit T j = i := (blackVisitPerm T).apply_symm_apply i
  obtain ⟨k, hk, he, hprior⟩ := firstReturn_of_contourGap hn T (q := q) rfl
    (firstReturn_contourGap hn T) j
  rw [hj] at he
  have h : SelectedTurn q keep (targetDart j) (targetDart i) := by
    apply (selectedTurn_iff_powers q keep _ _).mpr
    refine ⟨k, hk, he, ?_⟩
    intro r hr hrk
    obtain ⟨a, ha | ha⟩ := source_or_target ((q ^ r) (targetDart j))
    · rw [ha]
      change (!isDescent (bdgjsRawMap hn T ε) (sourceDart a)) = false
      rw [rawForward_isDescent_source]
      rfl
    · exact (hprior r hr hrk a ha).elim
  change SelectedTurn q.symm keep (R.rotation.edge (sourceDart i))
    (R.rotation.edge (sourceDart j))
  rw [show R.rotation.edge (sourceDart i) = _ from paired_source i,
    show R.rotation.edge (sourceDart j) = _ from paired_source j]
  exact selectedTurn_reverse h

def closedInverseDarts {m : ℕ} (R : RawOrientedPointedMap m) : List (Fin (2 * m)) :=
  (rawMobileData R).contourDarts ++ [rawRootSource R]

theorem length_closedInverseDarts {m : ℕ} (R : RawOrientedPointedMap m) :
    (closedInverseDarts R).length = 2 * m + 1 := by
  simp only [closedInverseDarts, List.length_append, rawContourDarts_length, List.length_singleton]

theorem closedInverseDarts_terminal {m : ℕ} (R : RawOrientedPointedMap m)
    (j : ℕ) (hj : j = 2 * m) :
    (closedInverseDarts R)[j]'(by rw [length_closedInverseDarts]; omega) = rawRootSource R := by
  have h : (closedInverseDarts R)[j]? = some (rawRootSource R) := by
    unfold closedInverseDarts
    rw [List.getElem?_append_right (by rw [rawContourDarts_length]; omega),
      show j - (rawMobileData R).contourDarts.length = 0 by rw [rawContourDarts_length]; omega]
    rfl
  rw [List.getElem?_eq_getElem (by rw [length_closedInverseDarts]; omega)] at h
  exact Option.some.inj h

theorem closedInverseDarts_isDescent {m : ℕ} (R : RawOrientedPointedMap m)
    (i : ℕ) (hi : i < (closedInverseDarts R).length) :
    isDescent R (closedInverseDarts R)[i] = true := by
  have hmem : (closedInverseDarts R)[i] ∈ closedInverseDarts R := List.getElem_mem hi
  rcases List.mem_append.mp hmem with h | h
  · exact rawContourDarts_isDescent R m true true (rawRootSource R) (rawRootSource_isDescent R) _ h
  · rw [List.mem_singleton.mp h]
    exact rawRootSource_isDescent R

theorem forwardContour_odd_of_even {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    let R := bdgjsRawMap hn T ε
    (closedInverseDarts R)[2 * i.1]'(by rw [length_closedInverseDarts]; omega) = sourceDart i →
    (closedInverseDarts R)[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      sourceDart ((blackVisitPerm T).symm i) := by
  intro R he
  let L := closedInverseDarts R
  let a := L[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega)
  let b := sourceDart ((blackVisitPerm T).symm i)
  have ht := rawContourDarts_order R (2 * i.1) (by
    change 2 * i.1 + 1 < L.length
    rw [length_closedInverseDarts]
    omega)
  change IncidenceTurn R (2 * i.1 % 2 == 1)
    (L[2 * i.1]'(by rw [length_closedInverseDarts]; omega)) a at ht
  rw [he, Nat.mul_mod_right] at ht
  have hs := forwardBlackTurn hn T ε i
  let A := R.rotation.edge
  let keep := fun e => !isDescent R e
  have ha' : isDescent R a = true := closedInverseDarts_isDescent R _ _
  have hb' : isDescent R b = true := rawForward_isDescent_source hn T ε _
  have ha : keep (A a) = true := by
    change (!isDescent R (R.rotation.edge a)) = true
    rw [isDescent_edge, ha']
    rfl
  have hb : keep (A b) = true := by
    change (!isDescent R (R.rotation.edge b)) = true
    rw [isDescent_edge, hb']
    rfl
  exact A.injective (selectedTurn_unique ha hb ht hs)

theorem forwardContour_even_next {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : Fin (n - 1)) :
    let R := bdgjsRawMap hn T ε
    (closedInverseDarts R)[2 * i.1]'(by rw [length_closedInverseDarts]; omega) = sourceDart i →
    (closedInverseDarts R)[2 * i.1 + 1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      sourceDart (finRotate (n - 1) i) := by
  intro R he
  let L := closedInverseDarts R
  let a := L[2 * i.1 + 1 + 1]'(by rw [length_closedInverseDarts]; omega)
  let j := (blackVisitPerm T).symm i
  let b := sourceDart (whiteVisitPerm T j)
  have ht := rawContourDarts_order R (2 * i.1 + 1) (by
    change 2 * i.1 + 1 + 1 < L.length
    rw [length_closedInverseDarts]
    omega)
  change IncidenceTurn R ((2 * i.1 + 1) % 2 == 1) (L[2 * i.1 + 1]'(by
    rw [length_closedInverseDarts]; omega)) a at ht
  rw [forwardContour_odd_of_even hn T ε i he, show (2 * i.1 + 1) % 2 = 1 by omega] at ht
  have ha : isDescent R a = true := closedInverseDarts_isDescent R _ _
  have hb : isDescent R b = true := rawForward_isDescent_source hn T ε _
  have h : a = b := selectedTurn_unique ha hb ht (forwardWhiteTurn hn T ε j)
  change a = _
  rw [h, show b = sourceDart (finRotate (n - 1) i) from
    congrArg sourceDart (whiteVisitPerm_black_symm T i)]

theorem rawRootSource_forward {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) :
    rawRootSource (bdgjsRawMap hn T ε) = sourceDart (⟨0, by omega⟩ : Fin (n - 1)) := by
  unfold rawRootSource
  rw [rawRootSign_forward]
  cases ε
  · exact paired_target _
  · rfl

theorem forwardContour_even {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (i : ℕ) (hi : i < n - 1) :
    (closedInverseDarts (bdgjsRawMap hn T ε))[2 * i]'(by rw [length_closedInverseDarts]; omega) =
      sourceDart ⟨i, hi⟩ := by
  let R := bdgjsRawMap hn T ε
  let L := closedInverseDarts R
  have hlen : L.length = 2 * (n - 1) + 1 := length_closedInverseDarts R
  induction i with
  | zero =>
    have hh := rawRootContour_head R hi
    have he : L[0]? = some (rawRootSource R) := by
      change (closedInverseDarts R)[0]? = _
      rw [closedInverseDarts, List.getElem?_append_left (by rw [rawContourDarts_length]; omega),
        ← List.head?_eq_getElem?, hh]
    have he' := (List.getElem?_eq_getElem (by omega : 0 < L.length)).symm.trans he
    exact (Option.some.inj he').trans (rawRootSource_forward hn T ε)
  | succ i ih =>
    let j : Fin (n - 1) := ⟨i, by omega⟩
    have hh := forwardContour_even_next hn T ε j (ih j.2)
    have hj : (finRotate (n - 1)) j = ⟨i + 1, hi⟩ := by
      have he := contourAdvance_succ j 0
      rw [contourAdvance_zero, Nat.zero_add] at he
      rw [he]
      apply Fin.ext
      change (i + 1) % (n - 1) = _
      exact Nat.mod_eq_of_lt hi
    rw [hj] at hh
    have he : 2 * (i + 1) = 2 * j.1 + 1 + 1 := by dsimp [j]; omega
    change L[2 * (i + 1)]'(by omega) = _
    rw [getElem_congr_idx he]
    exact hh

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContourRecognition.
/-!
# Recognizing an ordered tree from its labelled contour

If distinct vertices have distinct names, the return visits to the root split
the contour into the ordered contours of the child subtrees.
-/

open BGW.PlaneTree

namespace GrowthFragmentationMartingales.P61.Mobile

theorem flatMap_with_separator_inj {A : Type*} (r : A) (xs ys : List (List A))
    (hx : ∀ x ∈ xs, r ∉ x) (hy : ∀ y ∈ ys, r ∉ y)
    (h : xs.flatMap (· ++ [r]) = ys.flatMap (· ++ [r])) : xs = ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_singleton] at hlen
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_singleton] at hlen
      omega
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      let keep (a : A) := decide (a ≠ r)
      have ht (l s : List A) (hl : r ∉ l) : ((l ++ [r]) ++ s).takeWhile keep = l := by
        have hp : ∀ a ∈ l, keep a := fun a ha => decide_eq_true (fun he => hl (he ▸ ha))
        rw [List.append_assoc, List.takeWhile_append_of_pos hp]
        simp [keep]
      have he := congrArg (List.takeWhile keep) h
      rw [ht x _ (hx x List.mem_cons_self), ht y _ (hy y List.mem_cons_self)] at he
      subst y
      have hh := congrArg (List.drop (x ++ [r]).length) h
      rw [List.drop_left, List.drop_left] at hh
      exact congrArg (x :: ·) (ih ys (fun w hw => hx w (List.mem_cons_of_mem _ hw))
        (fun w hw => hy w (List.mem_cons_of_mem _ hw)) hh)

theorem child_address_valid (cs : List PlaneTree) (i : ℕ) (hi : i < cs.length)
    {a : List ℕ} (ha : cs[i].IsVertex a) : (node cs).IsVertex (i :: a) := by
  obtain ⟨s, hs⟩ := ha
  refine ⟨s, ?_⟩
  rwa [fringe?_node_cons, List.getElem?_eq_getElem hi, Option.bind_some]

theorem vertexContour_map_blocks {A : Type*} (cs : List PlaneTree)
    (f : List ℕ → A) :
    (node cs).vertexContour.map f = f [] ::
      (cs.mapIdx (fun i c => c.vertexContour.map (fun a => f (i :: a)))).flatMap (· ++ [f []]) := by
  rw [vertexContour_node, List.map_cons, List.map_flatten, map_mapIdx_apply,
    List.flatMap, map_mapIdx_apply]
  congr 2
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_mapIdx, List.map_append, List.map_map, List.map_singleton,
    Function.comp_def]

theorem tree_eq_of_injective_contour_labels {A : Type*} (s t : PlaneTree)
    (f g : List ℕ → A)
    (hf : Set.InjOn f {a | s.IsVertex a}) (hg : Set.InjOn g {a | t.IsVertex a})
    (h : s.vertexContour.map f = t.vertexContour.map g) : s = t := by
  induction s generalizing t f g with
  | node cs ih =>
    cases t with
    | node ds =>
      rw [vertexContour_map_blocks, vertexContour_map_blocks] at h
      obtain ⟨hr, h⟩ := List.cons.inj h
      let F := cs.mapIdx (fun i c => c.vertexContour.map (fun a => f (i :: a)))
      let G := ds.mapIdx (fun i c => c.vertexContour.map (fun a => g (i :: a)))
      change F.flatMap (· ++ [f []]) = G.flatMap (· ++ [g []]) at h
      have havoid {cs : List PlaneTree} {f : List ℕ → A}
          (hf : Set.InjOn f {a | (node cs).IsVertex a}) :
          ∀ b ∈ cs.mapIdx (fun i c => c.vertexContour.map (fun a => f (i :: a))),
            f [] ∉ b := by
        intro b hb hroot
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hroot
        have hv := child_address_valid cs i hi ((mem_vertexContour_iff cs[i] a).mp ha)
        have heq := hf hv (isVertex_nil _) he
        cases heq
      rw [← hr] at h
      have hb : F = G := flatMap_with_separator_inj (f []) F G (havoid hf)
        (by rw [hr]; exact havoid hg) h
      congr 1
      apply List.ext_getElem
      · have hlen := congrArg List.length hb
        simpa only [F, G, List.length_mapIdx] using hlen
      · intro i hi hj
        have hEq := congrArg (fun l : List (List A) => l[i]?) hb
        have hF : i < F.length := by simpa only [F, List.length_mapIdx] using hi
        have hG : i < G.length := by simpa only [G, List.length_mapIdx] using hj
        rw [List.getElem?_eq_getElem hF, List.getElem?_eq_getElem hG] at hEq
        have he := Option.some.inj hEq
        simp only [F, G, List.getElem_mapIdx] at he
        exact ih cs[i] (List.getElem_mem hi) ds[i] (fun a => f (i :: a)) (fun a => g (i :: a))
          (fun _ ha _ hb he => List.cons.inj (hf (child_address_valid cs i hi ha)
            (child_address_valid cs i hi hb) he) |>.2)
          (fun _ ha _ hb he => List.cons.inj (hg (child_address_valid ds i hj ha)
            (child_address_valid ds i hj hb) he) |>.2) he

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContourEndpoints.
/-!
# Incidence endpoints along the contour

A valid address identifies one vertex of the incidence graph. The dart of a
contour step identifies both endpoints at the consecutive contour positions.
-/

open BGW.PlaneTree

namespace GrowthFragmentationMartingales.P61.Mobile

def inverseAddressEnd {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → List ℕ → Option (InverseVertex R)
  | _, _, white, d, [] => some (inverseEnd R white d)
  | 0, _, _, _, _ :: _ => none
  | k + 1, root, white, d, i :: a =>
    ((rawMobileChildren R root white d)[i]?).bind (fun e =>
      inverseAddressEnd R k false (!white) e a)

theorem inverseAddressEnd_vertices {m : ℕ} (R : RawOrientedPointedMap m)
    (k : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R k root white d).tree.vertices.map (inverseAddressEnd R k root white d) =
      (inverseTraversalVertices R k root white d).map some := by
  induction k generalizing root white d with
  | zero => simp [rawMobileDataAux, inverseTraversalVertices, inverseAddressEnd]
  | succ k ih =>
    let cs := rawMobileChildren R root white d
    let t (e : Fin (2 * m)) := (rawMobileDataAux R k false (!white) e).tree
    have hnode : (rawMobileDataAux R (k + 1) root white d).tree = node (cs.map t) := by
      simp only [rawMobileDataAux, List.map_map, Function.comp_def, cs, t]
    rw [hnode, vertices_node, inverseTraversalVertices, List.map_cons, List.map_cons,
      List.map_flatten, map_mapIdx_apply, List.map_flatMap]
    congr 1
    apply congrArg List.flatten
    apply List.ext_getElem (by simp [cs])
    intro i hi hj
    have hc : i < cs.length := by simpa only [List.length_mapIdx, List.length_map] using hi
    simp only [List.getElem_mapIdx, List.getElem_map, List.map_map, Function.comp_def]
    rw [← ih false (!white) (cs[i]'hc)]
    apply List.map_congr_left
    intro a _
    rw [inverseAddressEnd, List.getElem?_eq_getElem hc]
    rfl

theorem inverseAddressEnd_inj {m : ℕ} (R : RawOrientedPointedMap m) :
    Set.InjOn (inverseAddressEnd R m true true (rawRootSource R))
      {a | (rawExpandedMobile R).IsVertex a} := by
  let t := rawExpandedMobile R
  let f := inverseAddressEnd R m true true (rawRootSource R)
  have hnodup : (t.vertices.map f).Nodup := by
    change ((rawMobileDataAux R m true true (rawRootSource R)).tree.vertices.map f).Nodup
    rw [inverseAddressEnd_vertices]
    exact (inverseTraversal_spec R m true true (rawRootSource R) (rawRootSource_isDescent R)).1.map
      (fun _ _ h => Option.some.inj h)
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_vertices_iff t a).mpr ha)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_vertices_iff t b).mpr hb)
  let i' : Fin (t.vertices.map f).length := ⟨i, by simpa only [List.length_map] using hi⟩
  let j' : Fin (t.vertices.map f).length := ⟨j, by simpa only [List.length_map] using hj⟩
  have hij : (t.vertices.map f)[i'.1] = (t.vertices.map f)[j'.1] := by
    simp only [List.getElem_map, i', j']
    exact hab
  have h : i' = j' := (List.nodup_iff_injective_getElem.mp hnodup) hij
  have he : i = j := congrArg Fin.val h
  exact getElem_congr_idx he

theorem inverseAddressEnd_trace {m : ℕ} (R : RawOrientedPointedMap m) (k : ℕ)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true)
    (a : List ℕ) (e : Fin (2 * m)) (he : (a, e) ∈ inverseContourTrace R k root white d) :
    inverseAddressEnd R k root white d a = some (inverseEnd R (addressParity white a) e) := by
  induction k generalizing root white d a e with
  | zero =>
    simp only [inverseContourTrace, List.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases white <;> rfl
  | succ k ih =>
    simp only [inverseContourTrace, List.mem_append, List.mem_flatten, List.mem_singleton,
      Prod.mk.injEq] at he
    rcases he with ⟨l, hl, he⟩ | ⟨rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hl
      have hmem := List.getElem_mem hi
      have hs := ((rawMobileChildren_spec R root white d hd).2 _).mp hmem
      rcases List.mem_cons.mp he with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hw : addressParity white [] = white := by cases white <;> rfl
        rw [hw, hs.2.1]
        rfl
      · obtain ⟨⟨b, c⟩, hb, he⟩ := List.mem_map.mp he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [inverseAddressEnd, List.getElem?_eq_getElem hi, Option.bind_some, addressParity_cons]
        exact ih false (!white) _ hs.1 b c hb
    · cases white <;> rfl

theorem closedInverseDarts_at_end {m : ℕ} (R : RawOrientedPointedMap m)
    (i : ℕ) (h : i < (closedInverseDarts R).length) :
    ∃ ha : i < (rawExpandedMobile R).vertexContour.length,
      inverseAddressEnd R m true true (rawRootSource R)
        ((rawExpandedMobile R).vertexContour[i]'ha) =
          some (inverseEnd R (i % 2 == 0) (closedInverseDarts R)[i]) := by
  let L := inverseContourTrace R m true true (rawRootSource R)
  let C := (rawExpandedMobile R).vertexContour
  let D := closedInverseDarts R
  have hC : L.map Prod.fst = C :=
    inverseContourTrace_addresses R m true true (rawRootSource R)
  have hD : L.map Prod.snd = D :=
    inverseContourTrace_darts R m true true (rawRootSource R)
  have hlen : L.length = D.length := by rw [← hD, List.length_map]
  have hi : i < L.length := by rw [hlen]; exact h
  have ha : i < C.length := by rw [← hC, List.length_map]; exact hi
  have hc : (L[i]'hi).1 = C[i]'ha := by
    have h := congrArg (fun l : List (List ℕ) => l[i]?) hC
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ha] at h
    exact Option.some.inj h
  have hd : (L[i]'hi).2 = D[i]'h := by
    have h' := congrArg (fun l : List (Fin (2 * m)) => l[i]?) hD
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h] at h'
    exact Option.some.inj h'
  refine ⟨ha, ?_⟩
  have hs := inverseAddressEnd_trace R m true true (rawRootSource R) (rawRootSource_isDescent R)
    (L[i]'hi).1 (L[i]'hi).2 (by
      have hmem : L[i] ∈ L := List.getElem_mem hi
      exact hmem)
  rw [hc, hd] at hs
  have hp : addressParity true (C[i]'ha) = (i % 2 == 0) := by
    unfold addressParity
    rw [vertexContour_parity (rawExpandedMobile R) i ha, ite_eq_left rfl]
  rw [hp] at hs
  exact hs

theorem incidenceTurn_same_end {m : ℕ} (R : RawOrientedPointedMap m)
    (white : Bool) {a b : Fin (2 * m)} (ha : isDescent R a = true) (hb : isDescent R b = true)
    (h : IncidenceTurn R white a b) : inverseEnd R white a = inverseEnd R white b := by
  cases white
  · let q := facePerm R.rotation
    obtain ⟨k, _, hk, _⟩ := (selectedTurn_iff_powers q.symm _ _ _).mp h
    have hc := ((Equiv.Perm.SameCycle.refl q.symm (R.rotation.edge a)).pow_right (n := k))
    rw [hk] at hc
    change Sum.inr (inverseIncidenceBlack R (descentOf R a)) =
      Sum.inr (inverseIncidenceBlack R (descentOf R b))
    simp only [descentOf, dite_eq_left ha, dite_eq_left hb]
    exact congrArg Sum.inr (Quotient.sound hc.of_inv)
  · let q := R.rotation.vertex
    obtain ⟨k, _, hk, _⟩ := (selectedTurn_iff_powers q _ _ _).mp h
    have hc := ((Equiv.Perm.SameCycle.refl q a).pow_right (n := k))
    rw [hk] at hc
    change Sum.inl (inverseIncidenceWhite R (descentOf R a)) =
      Sum.inl (inverseIncidenceWhite R (descentOf R b))
    simp only [descentOf, dite_eq_left ha, dite_eq_left hb]
    exact congrArg Sum.inl (Subtype.ext (Quotient.sound hc))

theorem closedInverseDarts_at_next_end {m : ℕ} (R : RawOrientedPointedMap m)
    (i : ℕ) (h : i + 1 < (closedInverseDarts R).length) :
    ∃ ha : i + 1 < (rawExpandedMobile R).vertexContour.length,
      inverseAddressEnd R m true true (rawRootSource R)
        ((rawExpandedMobile R).vertexContour[i + 1]'ha) =
          some (inverseEnd R (i % 2 == 1) ((closedInverseDarts R)[i]'(by omega))) := by
  obtain ⟨ha, hnext⟩ := closedInverseDarts_at_end R (i + 1) h
  refine ⟨ha, ?_⟩
  rw [hnext]
  have hp : ((i + 1) % 2 == 0) = (i % 2 == 1) := by
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with he | he
    · rw [he, show (i + 1) % 2 = 1 by omega]
      rfl
    · rw [he, show (i + 1) % 2 = 0 by omega]
      rfl
  rw [hp]
  exact congrArg some (incidenceTurn_same_end R _ (closedInverseDarts_isDescent R i (by omega))
    (closedInverseDarts_isDescent R (i + 1) h) (rawContourDarts_order R i h)).symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxForwardTree.
/-!
# Comparing the forward and inverse contour trees

On the inserted map, the endpoints of a contour incidence identify the corresponding
white and black vertices of the original expanded tree.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)

namespace GrowthFragmentationMartingales.P61.Mobile

theorem forwardWhiteEnd_eq_iff {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i j : Fin (n - 1)) :
    inverseEnd (bdgjsRawMap hn T ε) true (sourceDart i) =
      inverseEnd (bdgjsRawMap hn T ε) true (sourceDart j) ↔
      cellWhiteAddress T i = cellWhiteAddress T j := by
  let R := bdgjsRawMap hn T ε
  let G : OrbitClass R.rotation.vertex ≃ Option (LeafVertex T.1.tree) := insertedOrbitEquiv hn T
  have hG (i : Fin (n - 1)) : G (orbit R.rotation.vertex (sourceDart i)) =
      some (whiteContourLeaf T.1 (cellSource T i)) := by
    change cellDartVertex T (sourceDart i) = _
    rw [cellDartVertex, cellCorner_source]
    rfl
  simp only [inverseEnd, ite_true, descentOf, dite_eq_left (rawForward_isDescent_source hn T ε _),
    Sum.inl.injEq, Subtype.ext_iff]
  change orbit R.rotation.vertex (sourceDart i) = orbit R.rotation.vertex (sourceDart j) ↔ _
  rw [← G.injective.eq_iff, hG, hG, Option.some.injEq, ← cellWhiteCorner_eq_iff]
  constructor
  · exact congrArg (fun w : ExpandedWhiteVertex (jsExpandEven T.1.tree) => w.1.1)
  · intro h
    exact Subtype.ext (Subtype.ext h)

theorem forwardBlackEnd_eq_iff {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i j : Fin (n - 1)) :
    inverseEnd (bdgjsRawMap hn T ε) false (sourceDart i) =
      inverseEnd (bdgjsRawMap hn T ε) false (sourceDart j) ↔
      cellBlackAddress T i = cellBlackAddress T j := by
  let R := bdgjsRawMap hn T ε
  let q := facePerm R.rotation
  simp only [inverseEnd, Bool.false_eq_true, ite_false, descentOf,
    dite_eq_left (rawForward_isDescent_source hn T ε _), Sum.inr.injEq]
  change orbit q (R.rotation.edge (sourceDart i)) =
    orbit q (R.rotation.edge (sourceDart j)) ↔ _
  rw [show R.rotation.edge (sourceDart i) = _ from paired_source i,
    show R.rotation.edge (sourceDart j) = _ from paired_source j,
    face_orbit_iff_iterate_of_firstReturn q (previousBlackVisit T)
      (firstReturn_of_contourGap hn T rfl (firstReturn_contourGap hn T)) i j,
    previousBlackVisit_orbits hn T]
  constructor
  · exact congrArg (fun b : ExpandedBlackVertex (jsExpandEven T.1.tree) => b.1.1)
  · intro h
    exact Subtype.ext (Subtype.ext h)

def forwardAddressEnd {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (a : List ℕ) : Option (InverseVertex (bdgjsRawMap hn T ε)) := by
  classical
  exact if h : ∃ i, cellWhiteAddress T i = a then
    some (inverseEnd (bdgjsRawMap hn T ε) true (sourceDart (Classical.choose h)))
  else if h : ∃ i, cellBlackAddress T i = a then
    some (inverseEnd (bdgjsRawMap hn T ε) false (sourceDart (Classical.choose h)))
  else none

theorem forwardAddressEnd_white {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    forwardAddressEnd hn T ε (cellWhiteAddress T i) =
      some (inverseEnd (bdgjsRawMap hn T ε) true (sourceDart i)) := by
  have h : ∃ j, cellWhiteAddress T j = cellWhiteAddress T i := ⟨i, rfl⟩
  rw [forwardAddressEnd, dite_eq_left h]
  exact congrArg some ((forwardWhiteEnd_eq_iff hn T ε _ _).mpr (Classical.choose_spec h))

theorem forwardAddressEnd_black {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    forwardAddressEnd hn T ε (cellBlackAddress T i) =
      some (inverseEnd (bdgjsRawMap hn T ε) false (sourceDart i)) := by
  have hW : ¬ ∃ j, cellWhiteAddress T j = cellBlackAddress T i := by
    rintro ⟨j, hj⟩
    exact cellBlackAddress_ne_white T i j hj.symm
  have hB : ∃ j, cellBlackAddress T j = cellBlackAddress T i := ⟨i, rfl⟩
  rw [forwardAddressEnd, dite_eq_right hW, dite_eq_left hB]
  exact congrArg some ((forwardBlackEnd_eq_iff hn T ε _ _).mpr (Classical.choose_spec hB))

theorem forwardAddressEnd_inj {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) :
    Set.InjOn (forwardAddressEnd hn T ε) {a | (jsExpandEven T.1.tree).IsVertex a} := by
  classical
  let C := jsExpandEven T.1.tree
  have hcover (a : List ℕ) (ha : C.IsVertex a) :
      (∃ i, cellWhiteAddress T i = a) ∨ ∃ i, cellBlackAddress T i = a := by
    by_cases h : Even a.length
    · let w : ExpandedWhiteVertex C := ⟨⟨a, ha⟩, h⟩
      obtain ⟨j, hj⟩ := whiteContourLeaf_surjective T.1 (by have := T.2.1; omega)
        (expandedLeafEquiv T.1.tree w)
      let i := Fin.cast (congrArg (fun n : ℕ => n - 1) T.2.1) j
      have hi : expandedLeafEquiv T.1.tree (cellWhiteCorner T i) =
          expandedLeafEquiv T.1.tree w := hj
      exact Or.inl ⟨i, congrArg (fun v : ExpandedWhiteVertex C => v.1.1)
        ((expandedLeafEquiv T.1.tree).injective hi)⟩
    · let b : ExpandedBlackVertex C := ⟨⟨a, ha⟩, h⟩
      obtain ⟨i, hi⟩ := expandedBlackCorner_surjective T b
      exact Or.inr ⟨i, congrArg (fun v : ExpandedBlackVertex C => v.1.1) hi⟩
  intro a ha b hb h
  rcases hcover a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hcover b hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [forwardAddressEnd_white, forwardAddressEnd_white, Option.some.injEq,
      forwardWhiteEnd_eq_iff] at h
    exact h
  · rw [forwardAddressEnd_white, forwardAddressEnd_black, Option.some.injEq] at h
    cases h
  · rw [forwardAddressEnd_black, forwardAddressEnd_white, Option.some.injEq] at h
    cases h
  · rw [forwardAddressEnd_black, forwardAddressEnd_black, Option.some.injEq,
      forwardBlackEnd_eq_iff] at h
    exact h

theorem expandedTree_forward {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) : rawExpandedMobile (bdgjsRawMap hn T ε) = jsExpandEven T.1.tree := by
  let R := bdgjsRawMap hn T ε
  let F := inverseAddressEnd R (n - 1) true true (rawRootSource R)
  let G := forwardAddressEnd hn T ε
  let C := (jsExpandEven T.1.tree).vertexContour
  let D := (rawExpandedMobile R).vertexContour
  let L := closedInverseDarts R
  have hC : C.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hD : D.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, rawExpandedMobile_size_of_incidence]
    omega
  have hL : L.length = 2 * (n - 1) + 1 := length_closedInverseDarts R
  apply tree_eq_of_injective_contour_labels _ _ F G (inverseAddressEnd_inj R)
    (forwardAddressEnd_inj hn T ε)
  change D.map F = C.map G
  apply List.ext_getElem (by simp only [List.length_map, hC, hD])
  intro k hk hk'
  have hi : k < L.length := by simpa only [List.length_map, hD, hL] using hk
  obtain ⟨hdk, ht⟩ := closedInverseDarts_at_end R k hi
  simp only [List.getElem_map]
  change F (D[k]'hdk) = G (C[k]'(by simpa only [List.length_map] using hk'))
  change F (D[k]'hdk) = some (inverseEnd R (k % 2 == 0) L[k]) at ht
  rw [ht]
  have hCases : k = 2 * (n - 1) ∨ (k < 2 * (n - 1) ∧ (k % 2 = 0 ∨ k % 2 = 1)) := by omega
  rcases hCases with h | ⟨h, hmod | hmod⟩
  · let i : Fin (n - 1) := ⟨0, by omega⟩
    have hroot : C[k]? = some [] := by
      have he : C.getLast? = some [] := getLast?_vertexContour _
      rw [List.getLast?_eq_getElem?, hC, show 2 * (n - 1) + 1 - 1 = k by omega] at he
      exact he
    have hzero : some (cellWhiteAddress T i) = some [] := by
      have he : C.head? = some [] := head?_vertexContour _
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < C.length)] at he
      exact he
    have hck : C[k]'(by omega) = cellWhiteAddress T i := by
      rw [List.getElem?_eq_getElem (by omega : k < C.length)] at hroot
      exact Option.some.inj (hroot.trans hzero.symm)
    have hLk : L[k]'hi = sourceDart i :=
      (closedInverseDarts_terminal R k h).trans (rawRootSource_forward hn T ε)
    rw [hck, hLk, show k % 2 = 0 by omega]
    exact (forwardAddressEnd_white hn T ε i).symm
  · let i : Fin (n - 1) := ⟨k / 2, by omega⟩
    have he : k = 2 * i.1 := by dsimp [i]; omega
    have hck : C[k]'(by omega) = cellWhiteAddress T i := getElem_congr_idx he
    have hlk : L[k]'hi = sourceDart i := by
      rw [getElem_congr_idx he]
      exact forwardContour_even hn T ε i.1 i.2
    rw [hck, hlk, hmod]
    exact (forwardAddressEnd_white hn T ε i).symm
  · let i : Fin (n - 1) := ⟨k / 2, by omega⟩
    let j := (blackVisitPerm T).symm i
    have he : k = 2 * i.1 + 1 := by dsimp [i]; omega
    have hbj : previousBlackVisit T j = i := (blackVisitPerm T).apply_symm_apply i
    have hB : cellBlackAddress T i = cellBlackAddress T j := by
      rw [← hbj]
      exact congrArg (fun v : ExpandedBlackVertex (jsExpandEven T.1.tree) => v.1.1)
        (previousBlackVisit_preserves T j)
    have hck : C[k]'(by omega) = cellBlackAddress T i := getElem_congr_idx he
    have hlk : L[k]'hi = sourceDart j := by
      rw [getElem_congr_idx he]
      exact forwardContour_odd_of_even hn T ε i (forwardContour_even hn T ε i.1 i.2)
    rw [hck, hB, hlk, hmod]
    exact (forwardAddressEnd_black hn T ε j).symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxRecoveredTurns.
/-!
# First returns from the recovered tree

The odd contour dart has the black endpoint of the preceding white visit and the
white endpoint of the following visit. These endpoints determine its incidence.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)

namespace GrowthFragmentationMartingales.P61.Mobile

-- Adapted from BGW's closedInverseDarts_even, with the index proof kept explicit.
theorem closedInverseDarts_even {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    (closedInverseDarts R)[2 * i.1]'(by rw [length_closedInverseDarts]; omega) =
      (rawContourDescentEquiv R i).1 := by
  have hi : 2 * i.1 < (rawMobileData R).contourDarts.length := by
    rw [rawContourDarts_length]
    omega
  exact (List.getElem_append_left' hi [rawRootSource R]).symm

theorem finRotate_val_contour {m : ℕ} (i : Fin m) :
    (finRotate m i).1 = (i.1 + 1) % m := by
  have h := contourAdvance_succ i 0
  rw [contourAdvance_zero, Nat.zero_add] at h
  exact congrArg Fin.val h

theorem closedInverseDarts_next_even {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    (closedInverseDarts R)[2 * i.1 + 1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      (rawContourDescentEquiv R (finRotate m i)).1 := by
  by_cases hi : i.1 + 1 < m
  · have he : 2 * i.1 + 1 + 1 = 2 * (finRotate m i).1 := by
      rw [finRotate_val_contour, Nat.mod_eq_of_lt hi]
      omega
    rw [getElem_congr_idx he]
    exact closedInverseDarts_even R _
  · have hval : i.1 + 1 = m := by omega
    have hnext : finRotate m i = ⟨0, i.pos⟩ := Fin.ext (by
      rw [finRotate_val_contour, hval, Nat.mod_self])
    rw [hnext, ← closedInverseDarts_even]
    let L := closedInverseDarts R
    have hleft := closedInverseDarts_terminal R (2 * i.1 + 1 + 1) (by omega)
    have hhead := rawRootContour_head R i.pos
    rw [List.head?_eq_getElem?] at hhead
    rw [hleft]
    change rawRootSource R = L[0]'(by rw [length_closedInverseDarts]; omega)
    have hzero : L[0]? = some (rawRootSource R) := by
      change (closedInverseDarts R)[0]? = _
      rw [closedInverseDarts, List.getElem?_append_left (by rw [rawContourDarts_length]; omega)]
      exact hhead
    rw [List.getElem?_eq_getElem (by rw [length_closedInverseDarts]; omega : 0 < L.length)] at hzero
    exact (Option.some.inj hzero).symm

theorem expandedContour_nextWhite_address {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    (jsExpandEven T.1.tree).vertexContour[2 * i.1 + 1 + 1]'(by
      rw [length_vertexContour, size_jsExpandEven, T.2.1]; omega) =
      cellWhiteAddress T (finRotate (n - 1) i) := by
  let C := (jsExpandEven T.1.tree).vertexContour
  have hC : C.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  by_cases hi : i.1 + 1 < n - 1
  · have he : 2 * i.1 + 1 + 1 = 2 * (finRotate (n - 1) i).1 := by
      rw [finRotate_val_contour, Nat.mod_eq_of_lt hi]
      omega
    exact getElem_congr_idx he
  · have hv : i.1 + 1 = n - 1 := by omega
    have hl := getLast?_vertexContour (jsExpandEven T.1.tree)
    have hh := head?_vertexContour (jsExpandEven T.1.tree)
    change C.getLast? = some [] at hl
    change C.head? = some [] at hh
    have hnext : (finRotate (n - 1) i).1 = 0 := by
      rw [finRotate_val_contour, hv, Nat.mod_self]
    rw [List.getLast?_eq_getElem?, hC,
      show 2 * (n - 1) + 1 - 1 = 2 * i.1 + 1 + 1 by omega,
      List.getElem?_eq_getElem (by omega)] at hl
    rw [List.head?_eq_getElem?, ← show 2 * (finRotate (n - 1) i).1 = 0 by rw [hnext],
      List.getElem?_eq_getElem (by omega)] at hh
    exact Option.some.inj (hl.trans hh.symm)

theorem recoveredContour_odd {n K : ℕ} (T : LabelledMobileCell n K)
    (R : RawOrientedPointedMap (n - 1)) (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (i : Fin (n - 1)) :
    (closedInverseDarts R)[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega) =
      (rawContourDescentEquiv R ((blackVisitPerm T).symm i)).1 := by
  let j := (blackVisitPerm T).symm i
  let L := closedInverseDarts R
  let a := L[2 * i.1 + 1]'(by rw [length_closedInverseDarts]; omega)
  let b := (rawContourDescentEquiv R j).1
  let F := inverseAddressEnd R (n - 1) true true (rawRootSource R)
  let C := (jsExpandEven T.1.tree).vertexContour
  let D := (rawExpandedMobile R).vertexContour
  have hL : L.length = 2 * (n - 1) + 1 := length_closedInverseDarts R
  have hC : C.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hCD : D = C := congrArg PlaneTree.vertexContour hTree
  have hCk (k : ℕ) (hk : k < D.length) (hk' : k < C.length) : D[k] = C[k] :=
    List.getElem_of_eq hCD hk
  have hβ : previousBlackVisit T j = i := (blackVisitPerm T).apply_symm_apply i
  have hblack : cellBlackAddress T i = cellBlackAddress T j := by
    rw [← hβ]
    exact congrArg (fun v : ExpandedBlackVertex (jsExpandEven T.1.tree) => v.1.1)
      (previousBlackVisit_preserves T j)
  have hwhite : cellWhiteAddress T (finRotate (n - 1) i) = cellWhiteAddress T j := by
    rw [← whiteVisitPerm_black_symm T i]
    exact congrArg (fun v : ExpandedWhiteVertex (jsExpandEven T.1.tree) => v.1.1)
      ((cellWhiteCorner_eq_iff T _ _).mpr (nextWhiteVisit_preserves T j))
  obtain ⟨h₁, ha₁⟩ := closedInverseDarts_at_end R (2 * i.1 + 1) (by
    change 2 * i.1 + 1 < L.length
    omega)
  obtain ⟨h₂, ha₂⟩ := closedInverseDarts_at_next_end R (2 * i.1 + 1) (by
    change 2 * i.1 + 1 + 1 < L.length
    omega)
  obtain ⟨h₃, hb₁⟩ := closedInverseDarts_at_next_end R (2 * j.1) (by
    change 2 * j.1 + 1 < L.length
    omega)
  obtain ⟨h₄, hb₂⟩ := closedInverseDarts_at_end R (2 * j.1) (by
    change 2 * j.1 < L.length
    omega)
  change F D[2 * i.1 + 1] = some (inverseEnd R ((2 * i.1 + 1) % 2 == 0) a) at ha₁
  change F D[2 * i.1 + 1 + 1] = some (inverseEnd R ((2 * i.1 + 1) % 2 == 1) a) at ha₂
  change F D[2 * j.1 + 1] = some (inverseEnd R (2 * j.1 % 2 == 1) L[2 * j.1]) at hb₁
  change F D[2 * j.1] = some (inverseEnd R (2 * j.1 % 2 == 0) L[2 * j.1]) at hb₂
  rw [hCk _ h₁ (by omega), show (2 * i.1 + 1) % 2 = 1 by omega] at ha₁
  rw [hCk _ h₂ (by omega), expandedContour_nextWhite_address T i,
    show (2 * i.1 + 1) % 2 = 1 by omega] at ha₂
  rw [hCk _ h₃ (by omega), closedInverseDarts_even R, Nat.mul_mod_right] at hb₁
  rw [hCk _ h₄ (by omega), closedInverseDarts_even R, Nat.mul_mod_right] at hb₂
  change F (cellBlackAddress T i) = some (inverseEnd R false a) at ha₁
  change F (cellWhiteAddress T (finRotate (n - 1) i)) = some (inverseEnd R true a) at ha₂
  change F (cellBlackAddress T j) = some (inverseEnd R false b) at hb₁
  change F (cellWhiteAddress T j) = some (inverseEnd R true b) at hb₂
  rw [hblack] at ha₁
  rw [hwhite] at ha₂
  have hda : isDescent R a = true := closedInverseDarts_isDescent R _ _
  have hdb : isDescent R b = true := (rawContourDescentEquiv R j).2
  exact inverseEnd_eq_both R true hda hdb (Option.some.inj (ha₂.symm.trans hb₂))
    (Option.some.inj (ha₁.symm.trans hb₁))

theorem recoveredBlackTurn {n K : ℕ} (T : LabelledMobileCell n K)
    (R : RawOrientedPointedMap (n - 1)) (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (i : Fin (n - 1)) :
    IncidenceTurn R false (rawContourDescentEquiv R i).1
      (rawContourDescentEquiv R ((blackVisitPerm T).symm i)).1 := by
  have h := rawContourDarts_order R (2 * i.1) (by
    change 2 * i.1 + 1 < (closedInverseDarts R).length
    rw [length_closedInverseDarts]
    omega)
  have hlen := length_closedInverseDarts R
  change IncidenceTurn R (2 * i.1 % 2 == 1) ((closedInverseDarts R)[2 * i.1]'(by omega))
    ((closedInverseDarts R)[2 * i.1 + 1]'(by omega)) at h
  rw [closedInverseDarts_even R, recoveredContour_odd T R hTree i, Nat.mul_mod_right] at h
  exact h

theorem recoveredWhiteTurn {n K : ℕ} (T : LabelledMobileCell n K)
    (R : RawOrientedPointedMap (n - 1)) (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (i : Fin (n - 1)) :
    IncidenceTurn R true (rawContourDescentEquiv R i).1
      (rawContourDescentEquiv R (whiteVisitPerm T i)).1 := by
  let j := blackVisitPerm T i
  have h := rawContourDarts_order R (2 * j.1 + 1) (by
    change 2 * j.1 + 1 + 1 < (closedInverseDarts R).length
    rw [length_closedInverseDarts]
    omega)
  have hlen := length_closedInverseDarts R
  change IncidenceTurn R ((2 * j.1 + 1) % 2 == 1) ((closedInverseDarts R)[2 * j.1 + 1]'(by omega))
    ((closedInverseDarts R)[2 * j.1 + 1 + 1]'(by omega)) at h
  rw [recoveredContour_odd T R hTree j, closedInverseDarts_next_even,
    show (2 * j.1 + 1) % 2 = 1 by omega, ← whiteVisitPerm_black_symm T j,
    show (blackVisitPerm T).symm j = i from (blackVisitPerm T).symm_apply_apply i] at h
  exact h

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxRotationRecovery.
/-!
# Uniqueness of the map rotation from its incidence orders

The preceding ascending dart in a face determines the predecessor at an ascending
dart using rotations at strictly higher vertices. Once these predecessors are
known, the first returns to the descents determine the remaining arrows.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem faceReverse_apply {D : Type*} (α σ : Equiv.Perm D)
    (hα : Function.Involutive α) (x : D) : (α.trans σ).symm x = α (σ.symm x) := by
  apply (α.trans σ).injective
  rw [Equiv.apply_symm_apply, Equiv.trans_apply, hα, Equiv.apply_symm_apply]

theorem forwardPow_from_reversePow {D : Type*} (p : Equiv.Perm D)
    (a b : D) (k j : ℕ) (hj : j ≤ k) (h : (p.symm ^ k) a = b) :
    (p ^ j) b = (p.symm ^ (k - j)) a := by
  have hp : p.symm ^ j = (p ^ j).symm := by
    simp only [← Equiv.Perm.inv_def, inv_pow]
  have h' : (p.symm ^ (j + (k - j))) a = b := by rwa [Nat.add_sub_of_le hj]
  rw [pow_add, Equiv.Perm.mul_apply, hp] at h'
  rw [← h', Equiv.apply_symm_apply]

theorem faceReturn_height {D : Type*} (α σ : Equiv.Perm D)
    (hα : Function.Involutive α) (z : D → ℤ) (sel : D → Bool)
    (hz : ∀ d, z (σ d) = z d)
    (hstep : ∀ d, z (α d) = z d + (if sel d then -1 else 1))
    (a b : D) (hb : sel b = false) (k : ℕ) (hk : 0 < k)
    (hret : ((α.trans σ).symm ^ k) a = b)
    (hprior : ∀ j, 0 < j → j < k → (!sel (((α.trans σ).symm ^ j) a)) = false) :
    z b = z a + k - 2 ∧ ∀ j, j < k - 1 → z a < z (α (((α.trans σ) ^ j) b)) := by
  let p := α.trans σ
  have hsymm (d : D) : z (α (p.symm d)) = z d := by
    rw [faceReverse_apply _ _ hα, hα]
    rw [← hz (σ.symm d), Equiv.apply_symm_apply]
  have hclimb (j : ℕ) (hj : j < k) : z ((p.symm ^ j) a) = z a + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hsel : (!sel ((p.symm ^ (j + 1)) a)) = false := hprior _ (by omega) hj
      have hs : sel ((p.symm ^ (j + 1)) a) = true := by
        cases he : sel ((p.symm ^ (j + 1)) a) <;> simp_all
      have hh := hstep ((p.symm ^ (j + 1)) a)
      rw [hs] at hh
      change _ = _ + -1 at hh
      have he : z (α ((p.symm ^ (j + 1)) a)) = z ((p.symm ^ j) a) := by
        rw [pow_succ', Equiv.Perm.mul_apply, hsymm]
      rw [he, ih (by omega)] at hh
      omega
  have hbefore : z (α b) = z a + (k - 1 : ℕ) := by
    rw [← hret, show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hsymm]
    exact hclimb (k - 1) (by omega)
  have hlast := hstep b
  rw [hb] at hlast
  change _ = _ + 1 at hlast
  have hdist : z b = z a + k - 2 := by omega
  refine ⟨hdist, ?_⟩
  intro j hj
  cases j with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]; omega
  | succ j =>
    have hi : j + 1 ≤ k := by omega
    have he := forwardPow_from_reversePow p a b k (j + 1) hi hret
    change z a < z (α ((p ^ (j + 1)) b))
    rw [he]
    have hsel : (!sel ((p.symm ^ (k - (j + 1))) a)) = false := hprior _ (by omega) (by omega)
    have hs : sel ((p.symm ^ (k - (j + 1))) a) = true := by
      cases he : sel ((p.symm ^ (k - (j + 1))) a) <;> simp_all
    have hc := hclimb (k - (j + 1)) (by omega)
    rw [hstep, hs, hc]
    change z a < z a + ↑(k - (j + 1)) + -1
    omega

theorem rotation_eq_of_common_returns {D : Type*} [Finite D]
    (α σ τ : Equiv.Perm D) (hα : Function.Involutive α) (z : D → ℤ) (sel : D → Bool)
    (hnonneg : ∀ d, 0 ≤ z d) (hσ : ∀ d, z (σ d) = z d) (hτ : ∀ d, z (τ d) = z d)
    (hstep : ∀ d, z (α d) = z d + (if sel d then -1 else 1))
    (hwhite : ∀ a, sel a = true → ∃ b, sel b = true ∧
      SelectedTurn σ sel a b ∧ SelectedTurn τ sel a b)
    (hblack : ∀ a, sel a = false → ∃ b, sel b = false ∧
      SelectedTurn (α.trans σ).symm (fun x => !sel x) a b ∧
      SelectedTurn (α.trans τ).symm (fun x => !sel x) a b) :
    ∀ a, σ a = τ a := by
  classical
  let : Fintype D := Fintype.ofFinite D
  let M := (Finset.univ : Finset D).sup fun d => (z d).toNat
  have hM (d : D) : (z d).toNat ≤ M :=
    Finset.le_sup (f := fun d : D => (z d).toNat) (Finset.mem_univ d)
  let q := α.trans σ
  let r := α.trans τ
  suffices hh : ∀ k d, M - (z d).toNat = k → σ d = τ d from fun d => hh _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hd
    have hhigh (x : D) (hx : z d < z x) : σ x = τ x := by
      have h₁ := hnonneg d
      have h₂ := hM x
      exact ih _ (by omega) x rfl
    have hasc (a : D) (ha : z a = z d) (has : sel a = false) : σ.symm a = τ.symm a := by
      obtain ⟨b, hb, hq, hr⟩ := hblack a has
      obtain ⟨j, hj, heq, hpq⟩ := (selectedTurn_iff_powers q.symm _ a b).mp hq
      obtain ⟨l, hl, her, hpr⟩ := (selectedTurn_iff_powers r.symm _ a b).mp hr
      have hqH := faceReturn_height α σ hα z sel hσ hstep a b hb j hj heq hpq
      have hrH := faceReturn_height α τ hα z sel hτ hstep a b hb l hl her hpr
      have hjl : l = j := by have h₁ := hqH.1; have h₂ := hrH.1; omega
      subst l
      have he (i : ℕ) (hi : i ≤ j - 1) : (q ^ i) b = (r ^ i) b := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih (by omega)]
          have h := hqH.2 i (by omega)
          exact hhigh (α ((q ^ i) b)) (by rw [← ha]; exact h)
      have hpq := forwardPow_from_reversePow q a b j (j - 1) (by omega) heq
      have hpr := forwardPow_from_reversePow r a b j (j - 1) (by omega) her
      rw [show j - (j - 1) = 1 by omega, pow_one] at hpq hpr
      have hsame : q.symm a = r.symm a := hpq.symm.trans ((he _ le_rfl).trans hpr)
      rw [show q.symm a = α (σ.symm a) from faceReverse_apply _ _ hα _,
        show r.symm a = α (τ.symm a) from faceReverse_apply _ _ hα _] at hsame
      exact α.injective hsame
    have harrow (x : D) (hx : z x = z d) (hs : sel (σ x) = false) : σ x = τ x := by
      have h := hasc (σ x) ((hσ x).trans hx) hs
      rw [Equiv.symm_apply_apply] at h
      exact (τ.eq_symm_apply.mp h).symm
    cases hds : sel (σ d) with
    | false => exact harrow d rfl hds
    | true =>
      have hts : sel (τ d) = true := by
        cases hts : sel (τ d) with
        | true => rfl
        | false =>
          have h := hasc (τ d) (hτ d) hts
          rw [Equiv.symm_apply_apply] at h
          have he : τ d = σ d := σ.symm_apply_eq.mp h
          rw [he, hds] at hts
          cases hts
      obtain ⟨l, hl, hsel, hprior⟩ :=
        rotation_first_positive σ.symm (σ d) (fun a => sel a = true) hds
      let a := (σ.symm ^ l) (σ d)
      have hturn : SelectedTurn σ.symm sel (σ d) a :=
        (selectedTurn_iff_powers _ _ _ _).mpr ⟨l, hl, rfl,
          fun i hi hil => Bool.eq_false_iff.mpr (hprior i hi hil)⟩
      obtain ⟨j, hj, hret, hprev⟩ :=
        (selectedTurn_iff_powers σ sel a (σ d)).mp (selectedTurn_reverse hturn)
      have hlast : (σ ^ (j - 1)) a = d := by
        apply σ.injective
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
        exact hret
      have hheight (i : ℕ) : z ((σ ^ i) a) = z a := by
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
      have hza : z a = z d := by rw [← hheight (j - 1), hlast]
      have hpow (i : ℕ) (hi : i < j) : (σ ^ i) a = (τ ^ i) a := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih (by omega)]
          refine harrow _ ((hheight i).trans hza) ?_
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          exact hprev (i + 1) (by omega) hi
      have ht : SelectedTurn τ sel a (τ d) := by
        apply (selectedTurn_iff_powers _ _ _ _).mpr
        refine ⟨j, hj, ?_, ?_⟩
        · have he := hpow (j - 1) (by omega)
          rw [hlast] at he
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), pow_succ',
            Equiv.Perm.mul_apply, ← he]
        · intro i hi hij
          rw [← hpow i hij]
          exact hprev i hi hij
      obtain ⟨b, hb, hs, ht'⟩ := hwhite a hsel
      exact (selectedTurn_unique hds hb (selectedTurn_reverse hturn) hs).trans
        (selectedTurn_unique hts hb ht ht').symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxReinsertRotation.
/-!
# The reinserted vertex rotation

Dart relabelling identifies descents and the two incidence orders. The distance
labels then give the equality of the original and reinserted rotations.
-/

open BGW.Multitype.TwoType (jsExpandEven)

namespace GrowthFragmentationMartingales.P61.Mobile

theorem selectedTurn_map {D E : Type*} (e : D ≃ E) (q : Equiv.Perm D) (p : Equiv.Perm E)
    (h : ∀ x, e (q x) = p (e x)) (keep : D → Bool) (keep' : E → Bool)
    (hk : ∀ x, keep x = keep' (e x)) (a b : D) (ht : SelectedTurn q keep a b) :
    SelectedTurn p keep' (e a) (e b) := by
  obtain ⟨middle, hc, hm⟩ := ht
  refine ⟨middle.map e, ?_, ?_⟩
  · have he : (a :: middle ++ [b]).map e = e a :: middle.map e ++ [e b] := by
      simp
    rw [← he, List.isChain_map]
    exact hc.imp (fun x y hxy => (h x).symm.trans (congrArg e hxy))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hk y).symm.trans (hm y hy)

theorem reinsert_rotation_vertex {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (R : RawOrientedPointedMap (n - 1)) (ε : Bool)
    (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (c : ℤ)
    (hSource : ∀ i : Fin (n - 1), rawDistance (bdgjsRawMap hn T ε) (sourceDart i) =
      rawDistance R (rawContourDescentEquiv R i).1 + c) :
    let S := bdgjsRawMap hn T ε
    let p := pairedRelabel R (rawContourDescentEquiv R)
    ∀ d, p (S.rotation.vertex d) = R.rotation.vertex (p d) := by
  let S := bdgjsRawMap hn T ε
  let e := rawContourDescentEquiv R
  let p := pairedRelabel R e
  let α := R.rotation.edge
  let σ := R.rotation.vertex
  let τ := (p.symm.trans S.rotation.vertex).trans p
  let sel := isDescent R
  let z := rawDistance R
  have hα (x) : p (S.rotation.edge x) = α (p x) := pairedRelabel_edge R e x
  have hτ (x) : p (S.rotation.vertex x) = τ (p x) := by
    change _ = p (S.rotation.vertex (p.symm (p x)))
    rw [Equiv.symm_apply_apply]
  have hface (x) : p (facePerm S.rotation x) = (α.trans τ) (p x) := by
    change p (S.rotation.vertex (S.rotation.edge x)) = τ (α (p x))
    rw [hτ, hα]
  have hface' (x) : p ((facePerm S.rotation).symm x) = (α.trans τ).symm (p x) := by
    apply (α.trans τ).injective
    rw [Equiv.apply_symm_apply, ← hface, Equiv.apply_symm_apply]
  have hs (x) : isDescent S x = sel (p x) := by
    obtain ⟨i, rfl | rfl⟩ := source_or_target x
    · rw [pairedRelabel_source, rawForward_isDescent_source hn T ε]
      exact (e i).2.symm
    · rw [pairedRelabel_target, rawForward_isDescent_target hn T ε]
      change false = isDescent R (R.rotation.edge (e i).1)
      rw [isDescent_edge, (e i).2]
      rfl
  have hdist (x) : rawDistance S x = z (p x) + c := by
    obtain ⟨i, rfl | rfl⟩ := source_or_target x
    · rw [pairedRelabel_source]
      exact hSource i
    · have hs : rawDistance S (sourceDart i) = z (e i).1 + c := hSource i
      have ha : rawDistance S (sourceDart i) =
          rawDistance S (S.rotation.edge (sourceDart i)) + 1 :=
        of_decide_eq_true (rawForward_isDescent_source hn T ε i)
      have hb : z (e i).1 = z (α (e i).1) + 1 := of_decide_eq_true (e i).2
      rw [pairedRelabel_target]
      rw [show S.rotation.edge (sourceDart i) = targetDart i from paired_source i] at ha
      change rawDistance S (targetDart i) = z (α (e i).1) + c
      omega
  have hdist_vertex {m : ℕ} (M : RawOrientedPointedMap m) (x : Fin (2 * m)) :
      rawDistance M (M.rotation.vertex x) = rawDistance M x := by
    have h := rawDistance_symm_vertex M (M.rotation.vertex x)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hdistτ (x) : z (τ x) = z x := by
    obtain ⟨d, rfl⟩ := p.surjective x
    have ha := hdist (S.rotation.vertex d)
    have hb := hdist d
    rw [hτ] at ha
    have hc := hdist_vertex S d
    omega
  have hstep (d) : z (α d) = z d + (if sel d then -1 else 1) := by
    rcases mapDistance_step R d with hd | hd
    · have h : sel d = true := decide_eq_true hd
      rw [h]
      change z (α d) = z d + -1
      change z d = z (α d) + 1 at hd
      omega
    · have he : z (α d) = z d + 1 := hd
      have h : sel d = false := decide_eq_false (by change z d ≠ z (α d) + 1; omega)
      rw [h]
      exact he
  have hwhite (d) (hd : sel d = true) : ∃ b, sel b = true ∧
      SelectedTurn σ sel d b ∧ SelectedTurn τ sel d b := by
    obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
    have hd' : (e i).1 = d := congrArg Subtype.val hi
    let j := whiteVisitPerm T i
    have hR := recoveredWhiteTurn T R hTree i
    have hS := forwardWhiteTurn hn T ε i
    have hS' := selectedTurn_map p S.rotation.vertex τ hτ (isDescent S) sel hs
      (sourceDart i) (sourceDart j) hS
    rw [pairedRelabel_source, pairedRelabel_source, hd'] at hS'
    change SelectedTurn σ sel (e i).1 (e j).1 at hR
    rw [hd'] at hR
    exact ⟨(e j).1, (e j).2, hR, hS'⟩
  have hblack (d) (hd : sel d = false) : ∃ b, sel b = false ∧
      SelectedTurn (α.trans σ).symm (fun x => !sel x) d b ∧
      SelectedTurn (α.trans τ).symm (fun x => !sel x) d b := by
    have hd' : sel (α d) = true := by
      change isDescent R (R.rotation.edge d) = _
      rw [isDescent_edge]
      change (!sel d) = true
      rw [hd]
      rfl
    obtain ⟨i, hi⟩ := e.surjective ⟨α d, hd'⟩
    have hd'' : α (e i).1 = d := by
      rw [show (e i).1 = α d from congrArg Subtype.val hi, R.rotation.edge_involutive]
    let j := (blackVisitPerm T).symm i
    have hR := recoveredBlackTurn T R hTree i
    have hS := forwardBlackTurn hn T ε i
    have hS' := selectedTurn_map p (facePerm S.rotation).symm (α.trans τ).symm hface'
      (fun x => !isDescent S x) (fun x => !sel x) (fun x => congrArg Bool.not (hs x))
      (S.rotation.edge (sourceDart i)) (S.rotation.edge (sourceDart j)) hS
    rw [hα, hα, pairedRelabel_source, pairedRelabel_source, hd''] at hS'
    change SelectedTurn (α.trans σ).symm (fun x => !sel x) (α (e i).1) (α (e j).1) at hR
    rw [hd''] at hR
    refine ⟨α (e j).1, ?_, hR, hS'⟩
    change isDescent R (R.rotation.edge (e j).1) = false
    rw [isDescent_edge, (e j).2]
    rfl
  have he := rotation_eq_of_common_returns α σ τ R.rotation.edge_involutive z sel
    (fun x => by change 0 ≤ rawDistance R x; unfold rawDistance; positivity)
    (hdist_vertex R) hdistτ hstep hwhite hblack
  change ∀ d, p (S.rotation.vertex d) = σ (p d)
  intro d
  rw [hτ, he]

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobile.
/-!
# Labelled mobiles and the BDG/JS correspondence

[Mar18a], *On scaling limits of planar maps with stable face-degrees*, §§2.2--2.3, supplies the
root-zero well-labelling, direct DFS successors, and negative rooting. [Mar18b], *Scaling limits of
random bipartite planar maps with a prescribed degree sequence*, §§2.3--2.4, supplies the expanded
white-contour/JS construction. [KortchemskiMarzouk2021] supplies the biconditioned law.

The angle of each source corner is retained during dart insertion. The terminal DFS position
identifies with corner zero. Sign `true` orients the edge from source zero to its successor.
The map carrier records the dart rotations and root and point data up to their isomorphisms.
The inverse uses ordered distance-descent incidences and JS collapse.
-/


open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal


namespace GrowthFragmentationMartingales.P61.Mobile

open scoped LabelBridge LabelledMobileCell OrientedPointedMapCell OrientedRootedMapCell

open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsCollapseEven_jsExpandEven
  jsExpandEven_jsCollapseEven size_jsCollapseEven size_jsExpandEven)

theorem rawExpandedMobile_size {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawExpandedMobile R).size = m + 1 := by
  exact rawExpandedMobile_size_of_incidence R

theorem rawContourDart_bound {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    2 * i.1 < (rawMobileData R).contourDarts.length := by
  have h : (rawMobileData R).contourDarts.length + 2 = 2 * (rawExpandedMobile R).size :=
    rawMobileDataAux_length_add_two R m true true (rawRootSource R)
  rw [rawExpandedMobile_size] at h
  have hi := i.2
  omega

/-- The descending map dart at an ordinary white contour corner of the recovered mobile. -/
def bdgjsSourceDart {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    Fin (2 * m) :=
  (rawMobileData R).contourDarts[2 * i.1]'(rawContourDart_bound R i)

def rawInverseTree {m : ℕ} (R : RawOrientedPointedMap m) : PlaneTree :=
  jsCollapseEven (rawExpandedMobile R)

-- JS identifies the collapsed DFS index with the white contour index. The final
-- index returns to the root white vertex. Recenter each distance at that vertex.
def rawRecoveredLabel {n : ℕ}
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex) : ℤ :=
  let j := (rawInverseTree R).dfsEquiv.symm u
  let d := if hj : j.1 < n - 1 then bdgjsSourceDart R ⟨j.1, hj⟩ else rawRootSource R
  rawDistance R d - rawDistance R (rawRootSource R)

theorem rawInverseTree_cell_size {n : ℕ} (R : RawOrientedPointedMap (n - 1))
    (hn : 2 ≤ n) : (rawInverseTree R).size = n := by
  change (jsCollapseEven (rawExpandedMobile R)).size = n
  rw [size_jsCollapseEven, rawExpandedMobile_size]
  omega

theorem rawRecoveredLabel_corner {n : ℕ} (_hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (a : (rawInverseTree R).Vertex) :
    rawRecoveredLabel R a =
      rawCornerDistance R ((rawInverseTree R).dfsEquiv.symm a).val -
        rawDistance R (rawRootSource R) := by
  let j := (rawInverseTree R).dfsEquiv.symm a
  change rawDistance R (if hj : j.1 < n - 1 then bdgjsSourceDart R ⟨j.1, hj⟩
    else rawRootSource R) - rawDistance R (rawRootSource R) = _
  unfold rawCornerDistance
  by_cases hj : j.1 < n - 1
  · rw [dite_eq_left hj, List.getElem?_eq_getElem (rawContourDart_bound R ⟨j.1, hj⟩)]
    rfl
  · have hbound : (rawMobileData R).contourDarts.length ≤ 2 * j.1 := by
      rw [rawContourDarts_length]
      omega
    rw [dite_eq_right hj, List.getElem?_eq_none hbound]
    rfl

theorem rawRecoveredLabel_root {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) :
    rawRecoveredLabel R ⟨[], isVertex_nil (rawInverseTree R)⟩ = 0 := by
  let t := rawInverseTree R
  let u : t.Vertex := ⟨[], isVertex_nil t⟩
  have hroot : t.dfsEquiv ⟨0, t.size_pos⟩ = u := Subtype.ext (dfsEquiv_zero_val t)
  change rawRecoveredLabel R u = 0
  rw [rawRecoveredLabel_corner hn R u, ← hroot, Equiv.symm_apply_apply]
  change rawCornerDistance R 0 - rawDistance R (rawRootSource R) = 0
  rw [rawCornerDistance_zero R (by omega), sub_self]

theorem rawRecoveredLabel_chain {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) :
    let t := rawInverseTree R
    t.vertices.IsChain (fun a b =>
      addressLabelOf (rawRecoveredLabel R) b ≥
        addressLabelOf (rawRecoveredLabel R) a - 1) := by
  let t := rawInverseTree R
  have ht : t.size = n := rawInverseTree_cell_size R hn
  apply List.isChain_iff_getElem.mpr
  intro j hj
  have hb : j + 1 < t.size := by simpa only [length_vertices] using hj
  let i : Fin t.size := ⟨j, by omega⟩
  let k : Fin t.size := ⟨j + 1, hb⟩
  rw [← dfsEquiv_apply_val t i, ← dfsEquiv_apply_val t k,
    addressLabelOf_vertex _ (t.dfsEquiv k), addressLabelOf_vertex _ (t.dfsEquiv i),
    rawRecoveredLabel_corner hn R, rawRecoveredLabel_corner hn R, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have he := rawCornerDistance_succ R j (by omega)
  change rawCornerDistance R (j + 1) - rawDistance R (rawRootSource R) ≥
    rawCornerDistance R j - rawDistance R (rawRootSource R) - 1
  omega

theorem rawRecoveredLabel_last {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex)
    (h : 0 < outdegree u) :
    rawRecoveredLabel R (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) =
      rawRecoveredLabel R u := by
  let t := rawInverseTree R
  let v := childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  have ht : t.size = n := rawInverseTree_cell_size R hn
  have hb (a : t.Vertex) : (t.dfsEquiv.symm a).val ≤ n - 1 := by
    have ha := (t.dfsEquiv.symm a).isLt
    omega
  change rawRecoveredLabel R v = _
  rw [rawRecoveredLabel_corner hn R, rawRecoveredLabel_corner hn R,
    rawCornerDistance_congr R _ _ (hb v) (hb u)
      (collapsed_last_child_corner_eq (rawExpandedMobile R) u h)]

theorem rawRecoveredLabel_first {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex)
    (h : 0 < outdegree u) :
    rawRecoveredLabel R (childVertex u ⟨0, h⟩) ≥ rawRecoveredLabel R u - 1 := by
  exact (dfs_child_bounds (rawRecoveredLabel R) (rawRecoveredLabel_chain hn R)
    (rawRecoveredLabel_last hn R) u).1 h

theorem rawRecoveredLabel_step {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex)
    (i : ℕ) (hi : i + 1 < outdegree u) :
    rawRecoveredLabel R (childVertex u ⟨i + 1, hi⟩) ≥
      rawRecoveredLabel R (childVertex u ⟨i, by omega⟩) - 1 := by
  exact (dfs_child_bounds (rawRecoveredLabel R) (rawRecoveredLabel_chain hn R)
    (rawRecoveredLabel_last hn R) u).2 i hi

noncomputable def rawRecoveredLabelled {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) : WellLabelledPlaneTree where
  tree := rawInverseTree R
  label := rawRecoveredLabel R
  label_root := rawRecoveredLabel_root hn R
  label_first := rawRecoveredLabel_first hn R
  label_step := rawRecoveredLabel_step hn R
  label_last := rawRecoveredLabel_last hn R

theorem rawRecoveredLabelled_leaves {n K : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (hV : rawVertexCount R.rotation = K + 1) :
    (rawRecoveredLabelled hn R).tree.degreeCount 0 = K := by
  have h := rawInverseTree_degreeCount_zero R
  rw [hV] at h
  change (jsCollapseEven (rawExpandedMobile R)).degreeCount 0 = K
  omega

theorem rawRecoveredLabelled_mem {n K : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (hV : rawVertexCount R.rotation = K + 1) :
    (rawRecoveredLabelled hn R).tree.size = n ∧
      (rawRecoveredLabelled hn R).tree.degreeCount 0 = K := by
  constructor
  · exact rawInverseTree_cell_size R hn
  · exact rawRecoveredLabelled_leaves hn R hV

theorem bdgjsSourceDart_map {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m)))
    (h : (rawMobileData R).contourDarts.map e = (rawMobileData S).contourDarts)
    (i : Fin m) : e (bdgjsSourceDart R i) = bdgjsSourceDart S i := by
  have he := congrArg (fun l : List (Fin (2 * m)) => l[2 * i.1]?) h
  rw [List.getElem?_map, List.getElem?_eq_getElem (rawContourDart_bound R i),
    List.getElem?_eq_getElem (rawContourDart_bound S i)] at he
  exact Option.some.inj he

theorem rawInverseIso {n : ℕ} (hn : 2 ≤ n) {R S : RawOrientedPointedMap (n - 1)}
    (h : RawOrientedMapIso R S) :
    (rawRecoveredLabelled hn R, rawRootSign R) =
      (rawRecoveredLabelled hn S, rawRootSign S) := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  have hsign : rawRootSign R = rawRootSign S := by
    unfold rawRootSign
    rw [isDescent_congr e hα hσ hp, hr]
  have hroot : e (rawRootSource R) = rawRootSource S := by
    unfold rawRootSource
    rw [hsign]
    cases rawRootSign S
    · exact (hα _).trans (congrArg S.rotation.edge hr)
    · exact hr
  have hdata := rawMobileDataAux_iso e hα hσ hp (n - 1) true true (rawRootSource R)
  rw [hroot] at hdata
  have htree : rawInverseTree R = rawInverseTree S :=
    congrArg jsCollapseEven hdata.1
  have hsource (i : Fin (n - 1)) : e (bdgjsSourceDart R i) = bdgjsSourceDart S i :=
    bdgjsSourceDart_map e hdata.2 i
  have hdistRoot : rawDistance R (rawRootSource R) = rawDistance S (rawRootSource S) := by
    rw [rawDistance_congr e hα hσ hp, hroot]
  refine Prod.ext (wellLabelled_ext_address htree ?_) hsign
  intro a ha hb
  let jR := (rawInverseTree R).dfsEquiv.symm ⟨a, ha⟩
  let jS := (rawInverseTree S).dfsEquiv.symm ⟨a, hb⟩
  have hj : jR.1 = jS.1 := dfs_index_eq htree a ha hb
  change rawRecoveredLabel R ⟨a, ha⟩ = rawRecoveredLabel S ⟨a, hb⟩
  unfold rawRecoveredLabel
  change rawDistance R (if h : jR.1 < n - 1 then bdgjsSourceDart R ⟨jR.1, h⟩
      else rawRootSource R) - rawDistance R (rawRootSource R) =
    rawDistance S (if h : jS.1 < n - 1 then bdgjsSourceDart S ⟨jS.1, h⟩
      else rawRootSource S) - rawDistance S (rawRootSource S)
  by_cases hR : jR.1 < n - 1
  · have hS : jS.1 < n - 1 := hj ▸ hR
    have hfin : (⟨jR.1, hR⟩ : Fin (n - 1)) = ⟨jS.1, hS⟩ := Fin.ext hj
    rw [dite_eq_left hR, dite_eq_left hS, rawDistance_congr e hα hσ hp, hsource, hfin, hdistRoot]
  · have hS : ¬ jS.1 < n - 1 := hj ▸ hR
    rw [dite_eq_right hR, dite_eq_right hS, hdistRoot]

def bdgjsInverseRaw {n : ℕ} (hn : 2 ≤ n) :
    OrientedRootedPointedBipartiteMap (n - 1) → WellLabelledPlaneTree × Bool :=
  OrientedRootedPointedBipartiteMap.elim (fun R => (rawRecoveredLabelled hn R, rawRootSign R))
    (fun _ _ => rawInverseIso hn)

theorem bdgjsInverseRaw_mem {n K : ℕ} (hn : 2 ≤ n)
    (M : OrientedPointedMapCell n K) :
    (bdgjsInverseRaw hn M.1).1.tree.size = n ∧
      (bdgjsInverseRaw hn M.1).1.tree.degreeCount 0 = K := by
  obtain ⟨M, hV⟩ := M
  revert hV
  exact Quotient.inductionOn M (fun R hV => rawRecoveredLabelled_mem hn R hV)

def bdgjsInverseFunction {n K : ℕ} (hn : 2 ≤ n) :
    OrientedPointedMapCell n K → OrientedLabelledMobileCell n K :=
  fun M =>
    let x := bdgjsInverseRaw hn M.1
    (⟨x.1, bdgjsInverseRaw_mem hn M⟩, x.2)

theorem rawExpandedMobile_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    rawExpandedMobile (bdgjsRawMap hn T ε) = jsExpandEven T.1.tree := by
  exact expandedTree_forward hn T ε

-- Raw contour enumeration is intrinsic to the root, including on renumbered representatives.
theorem rawContourSource_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    bdgjsSourceDart (bdgjsRawMap hn T ε) i = sourceDart i := by
  exact (closedInverseDarts_even _ i).symm.trans (forwardContour_even hn T ε i.1 i.2)

theorem bdgjsMapFunction_leftInverse {n K : ℕ} (hn : 2 ≤ n) :
    Function.LeftInverse (@bdgjsInverseFunction n K hn) (@bdgjsMapFunction n K hn) := by
  rintro ⟨T, ε⟩
  let R := bdgjsRawMap hn T ε
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  change (⟨rawRecoveredLabelled hn R, _⟩, rawRootSign R) = (T, ε)
  refine Prod.ext (Subtype.ext (wellLabelled_ext_address ?_ ?_)) (rawRootSign_forward hn T ε)
  · change rawInverseTree R = T.1.tree
    rw [rawInverseTree, rawExpandedMobile_forward, jsCollapseEven_jsExpandEven]
  · have ht : rawInverseTree R = T.1.tree := by
      rw [rawInverseTree, rawExpandedMobile_forward, jsCollapseEven_jsExpandEven]
    have hroot : rawRootSource R = sourceDart i₀ := by
      unfold rawRootSource
      rw [rawRootSign_forward]
      cases ε
      · exact paired_target i₀
      · rfl
    have hs (i : Fin (n - 1)) : rawDistance R (sourceDart i) =
        T.1.label (T.1.tree.dfsEquiv (sourceCorner T.1 (cellSource T i))) -
          (minLabel T.1 - 1) := by
      rw [rawDistance_forward, cellDartVertex, cellCorner_source]
      change T.1.label (bdgjsWhiteContourLeaf T.1 _).1 - (minLabel T.1 - 1) = _
      rw [bdgjs_whiteContour_label]
    have hj₀ : sourceCorner T.1 (cellSource T i₀) = ⟨0, T.1.tree.size_pos⟩ := Fin.ext rfl
    have hlabel₀ : T.1.tree.dfsEquiv ⟨0, T.1.tree.size_pos⟩ =
        ⟨[], isVertex_nil T.1.tree⟩ := Subtype.ext (dfsEquiv_zero_val T.1.tree)
    have hd₀ : rawDistance R (rawRootSource R) = -(minLabel T.1 - 1) := by
      rw [hroot, hs, hj₀, hlabel₀, T.1.label_root, zero_sub]
    intro a ha hb
    let u : T.1.tree.Vertex := ⟨a, hb⟩
    let j := (rawInverseTree R).dfsEquiv.symm ⟨a, ha⟩
    let j' := T.1.tree.dfsEquiv.symm u
    have hj : j.1 = j'.1 := dfs_index_eq ht a ha hb
    change rawRecoveredLabel R ⟨a, ha⟩ = T.1.label u
    change rawDistance R (if h : j.1 < n - 1 then bdgjsSourceDart R ⟨j.1, h⟩
      else rawRootSource R) - rawDistance R (rawRootSource R) = T.1.label u
    by_cases h : j.1 < n - 1
    · have hi : sourceCorner T.1 (cellSource T ⟨j.1, h⟩) = j' := Fin.ext hj
      rw [dite_eq_left h, rawContourSource_forward, hs, hi, Equiv.apply_symm_apply, hd₀]
      omega
    · have hlast : j' = ⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩ :=
        Fin.ext (by
          change j'.1 = T.1.tree.size - 1
          have hj' := j'.2
          have hsize := T.2.1
          omega)
      have hu : T.1.tree.dfsEquiv j' = u := T.1.tree.dfsEquiv.apply_symm_apply u
      rw [dite_eq_right h, sub_self, ← hu, hlast, ← bdgjs_whiteContour_label,
        bdgjs_whiteContour_projection, rightmostLeafProjection_terminal,
        ← bdgjs_whiteContour_projection, bdgjs_whiteContour_label, hlabel₀, T.1.label_root]

theorem bdgjsMapFunction_rightInverse {n K : ℕ} (hn : 2 ≤ n) :
    Function.RightInverse (@bdgjsInverseFunction n K hn) (@bdgjsMapFunction n K hn) := by
  rintro ⟨M, hM⟩
  revert hM
  refine Quotient.inductionOn M ?_
  intro R hR
  have hV : rawVertexCount R.rotation = K + 1 := hR
  let T : LabelledMobileCell n K :=
    ⟨rawRecoveredLabelled hn R, rawRecoveredLabelled_mem hn R hV⟩
  change bdgjsMapFunction hn (T, rawRootSign R) =
    ⟨OrientedRootedPointedBipartiteMap.ofRaw R, hR⟩
  apply Subtype.ext
  apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
  let S := bdgjsRawMap hn T (rawRootSign R)
  change RawOrientedMapIso S R
  let e := rawContourDescentEquiv R
  have he (i : Fin (n - 1)) : (e i).1 = bdgjsSourceDart R i := rfl
  have hlabel (i : Fin (n - 1)) : whiteContourLabel T.1 (cellSource T i) =
      rawDistance R (bdgjsSourceDart R i) - rawDistance R (rawRootSource R) := by
    change T.1.label (bdgjsWhiteContourLeaf T.1 (sourceCorner T.1 (cellSource T i))).1 = _
    rw [bdgjs_whiteContour_label]
    have hs : (rawInverseTree R).size = n := T.2.1
    let j : Fin (rawInverseTree R).size := ⟨i.1, by have := i.2; omega⟩
    change rawRecoveredLabel R ((rawInverseTree R).dfsEquiv j) = _
    rw [rawRecoveredLabel_corner hn R, Equiv.symm_apply_apply]
    unfold rawCornerDistance
    rw [List.getElem?_eq_getElem (rawContourDart_bound R i)]
    rfl
  suffices hσ : ∀ d, pairedRelabel R e (S.rotation.vertex d) =
      R.rotation.vertex (pairedRelabel R e d) by
    refine ⟨pairedRelabel R e, pairedRelabel_edge R e, hσ, ?_, ?_⟩
    · let i : Fin (n - 1) := ⟨0, by omega⟩
      change pairedRelabel R e (if rawRootSign R then sourceDart i else targetDart i) = R.rootDart
      apply pairedRelabel_root R e i
      rw [he]
      have hhead := rawRootContour_head R i.pos
      have hbound : 0 < (rawMobileData R).contourDarts.length := rawContourDart_bound R i
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hbound] at hhead
      exact Option.some.inj hhead
    · have hsize : 1 < T.1.tree.size := by rw [T.2.1]; omega
      let a := minimumSource T.1 hsize
      let w := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) a
      change orbit R.rotation.vertex (pairedRelabel R e (targetDart w)) = R.point
      rw [pairedRelabel_target]
      apply minimal_descending_target
      have hm : whiteContourLabel T.1 (cellSource T w) = minLabel T.1 := by
        rw [show cellSource T w = a from Fin.ext rfl]
        exact minimumSource_minimal T.1 hsize
      intro d
      obtain ⟨i, rfl⟩ := e.surjective d
      have hle : minLabel T.1 ≤ whiteContourLabel T.1 (cellSource T i) := by
        apply Finset.min'_le
        exact Finset.mem_image.mpr
          ⟨(whiteContourLeaf T.1 (cellSource T i)).1, Finset.mem_univ _, rfl⟩
      rw [← hm, hlabel w, hlabel i] at hle
      rw [he w, he i]
      omega
  refine reinsert_rotation_vertex hn T R (rawRootSign R)
    (jsExpandEven_jsCollapseEven (rawExpandedMobile R)).symm
    (-rawDistance R (rawRootSource R) - (minLabel T.1 - 1)) ?_
  intro i
  rw [rawDistance_forward, cellDartVertex, cellCorner_source]
  change whiteContourLabel T.1 (cellSource T i) - (minLabel T.1 - 1) = _
  rw [hlabel, he]
  omega

-- Adapted from BGW.RandomMaps.bdgjs_orientedEquiv.
/-- The constructive cellwise BDG/JS equivalence. -/
def bdgjs_orientedEquiv {n K : ℕ} (hn : 2 ≤ n) :
    OrientedLabelledMobileCell n K ≃ OrientedPointedMapCell n K where
  toFun := bdgjsMapFunction hn
  invFun := bdgjsInverseFunction hn
  left_inv := bdgjsMapFunction_leftInverse hn
  right_inv := bdgjsMapFunction_rightInverse hn

/-- Existence is a corollary of the construction, not its specification. -/
theorem bdgjs_orientedEquiv_exists {n K : ℕ} (hn : 2 ≤ n) :
    Nonempty (OrientedLabelledMobileCell n K ≃ OrientedPointedMapCell n K) := by
  exact ⟨bdgjs_orientedEquiv hn⟩

/-- Construct an oriented pointed map from a labelled tree and a sign. -/
def bdgjsMap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool) :
    OrientedPointedMapCell n K := bdgjs_orientedEquiv hn (T, ε)

/--
Recover the root-zero labelled tree through BDG inversion and JS collapse.

On a one-edge negative map, e₋ is the distinguished point and there is no next face, so Mar18a's
literal first-child rule cannot be applied. The implemented inverse instead normalizes to the
descending dart, roots the incidence tree at e₊ with the root-dart incidence first, then applies
JS collapse.
-/
def bdgjsTree {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) :
    LabelledMobileCell n K := (bdgjsInverseFunction hn M).1

/-- Recover the root orientation by distance descent across its root edge. -/
def bdgjsSign {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) : Bool :=
  (bdgjsInverseFunction hn M).2

/-- Tree-map-tree inversion with the same external sign. -/
theorem bdgjsTree_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) : bdgjsTree hn (bdgjsMap hn T ε) = T := by
  exact congrArg Prod.fst ((bdgjs_orientedEquiv hn).left_inv (T, ε))

/-- Map-tree-map inversion, including the root dart. -/
theorem bdgjsMap_bdgjsTree {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) :
    bdgjsMap hn (bdgjsTree hn M) (bdgjsSign hn M) = M := by
  exact (bdgjs_orientedEquiv hn).right_inv M

/-- The distance test recovers the sign used to orient the root. -/
theorem bdgjsSign_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) : bdgjsSign hn (bdgjsMap hn T ε) = ε := by
  exact rawRootSign_forward hn T ε

/-- Changing only the sign reverses the root dart. -/
theorem bdgjsMap_not {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool) :
    (bdgjsMap hn T (!ε)).1 = reverseRootOrientation (bdgjsMap hn T ε).1 := by
  cases ε with
  | false =>
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    change pairedDart (targetDart ⟨0, by omega⟩) = sourceDart ⟨0, by omega⟩
    apply Fin.ext
    simp [pairedDart, sourceDart, targetDart]
  | true =>
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    change pairedDart (sourceDart ⟨0, by omega⟩) = targetDart ⟨0, by omega⟩
    apply Fin.ext
    simp [pairedDart, sourceDart, targetDart]

/-- Both signs forget to the same un-oriented pointed map. -/
theorem forgetRootOrientation_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    forgetRootOrientation (bdgjsMap hn T ε).1 =
      forgetRootOrientation (bdgjsMap hn T (!ε)).1 := by
  rw [bdgjsMap_not, forgetRootOrientation_reverseRootOrientation]

/-- The two signs produce different oriented images. -/
theorem bdgjsMap_true_ne_false {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    bdgjsMap hn T true ≠ bdgjsMap hn T false := by
  intro h
  have hs := congrArg (fun M => bdgjsSign hn M) h
  rw [bdgjsSign_bdgjsMap, bdgjsSign_bdgjsMap] at hs
  contradiction

/-- An un-oriented pointed map has exactly two oriented roots. -/
theorem card_rootOrientations {m : ℕ} (M : RootedPointedBipartiteMap m) :
    Nat.card (rootOrientations M) = 2 := by
  exact card_rootOrientations_proof M

/-- Every signed oriented fibre above an un-oriented pointed-map cell has two elements. -/
theorem bdgjs_twoToOne {n K : ℕ} (M : RootedPointedMapCell n K) :
    Nat.card {O : OrientedPointedMapCell n K //
      forgetRootOrientation O.1 = M.1} = 2 := by
  have hcount (P : OrientedRootedPointedBipartiteMap (n - 1)) :
      rootedVertexCount (forgetRootOrientation P) = orientedVertexCount P := by
    induction P using Quotient.inductionOn with
    | _ R => rfl
  let E : {O : OrientedPointedMapCell n K // forgetRootOrientation O.1 = M.1} ≃
      rootOrientations M.1 :=
    { toFun := fun P => ⟨P.1.1, P.2⟩
      invFun := fun P => ⟨⟨P.1, by
        rw [← hcount]
        exact (congrArg rootedVertexCount P.2).trans M.2⟩, P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr E).trans (card_rootOrientations M.1)

/-- An edge orbit has the two prescribed endpoint vertex orbits. -/
def EdgeConnects {m : ℕ} (R : BDGJSRotationSystem m)
    (e : OrbitClass R.edge) (v w : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit R.edge d = e ∧
    ((orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w) ∨
      (orbit R.vertex d = w ∧ orbit R.vertex (R.edge d) = v))

/-- Incidence of a facial corner with a map vertex. -/
def FaceCorner {m : ℕ} (R : BDGJSRotationSystem m)
    (f : OrbitClass (facePerm R)) (v : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit (facePerm R) d = f ∧ orbit R.vertex d = v

/-- The cardinality of one face orbit, counted with corner multiplicity. -/
def faceDegree {m : ℕ} {R : BDGJSRotationSystem m} (f : OrbitClass (facePerm R)) : ℕ :=
  Nat.card {d // orbit (facePerm R) d = f}

/-- The degree of a face is the number of darts in its face orbit. -/
theorem faceDegree_eq_natCard_orbit {m : ℕ} {R : BDGJSRotationSystem m}
    (f : OrbitClass (facePerm R)) :
    faceDegree f = Nat.card {d : Fin (2 * m) // orbit (facePerm R) d = f} := by
  rw [faceDegree]

/--
The edge, face, and vertex correspondences over a raw representative of the BDG image.
The right face of a descending dart `d` is `orbit (facePerm R) (R.edge d)`.
-/
theorem bdgjs_geometry {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    ∃ (e : Fin (n - 1) ≃ OrbitClass R.rotation.edge)
      (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation))
      (v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
      (∀ u,
        let j := T.1.tree.dfsEquiv.symm u.1
        let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
        f u = orbit (facePerm R.rotation) (R.rotation.edge (bdgjsSourceDart R i))) ∧
      (∀ u, faceDegree (f u) = 2 * outdegree u.1) ∧
      (∀ u, shiftedLabel T.1 u.1 =
        ((mapSimpleGraph R.rotation).dist (v u).1 R.point : ℤ)) ∧
      (∀ i : Fin (n - 1),
        let d := bdgjsSourceDart R i
        let a : Fin (T.1.tree.size - 1) := ⟨i.1, by simpa only [T.2.1] using i.2⟩
        let source := (v (rightmostLeafProjection T.1 ⟨a.1, by omega⟩)).1
        let target := match bdgjsSuccessor T.1 a with
          | some j => (v (rightmostLeafProjection T.1 ⟨j.1, by omega⟩)).1
          | none => R.point
        e i = orbit R.rotation.edge d ∧
          orbit R.rotation.vertex d = source ∧
          orbit R.rotation.vertex (R.rotation.edge d) = target) ∧
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        FaceCorner R.rotation (f u) (v (rightmostLeafProjection T.1 j)).1) ∧
      (∀ h : 0 < n - 1,
        let i : Fin (n - 1) := ⟨0, h⟩
        let d := bdgjsSourceDart R i
        R.rootDart = (if ε then d else R.rotation.edge d) ∧
          orbit R.rotation.edge R.rootDart = e i) := by
  let S := bdgjsRawMap hn T ε
  have hSR : OrientedRootedPointedBipartiteMap.ofRaw S =
      OrientedRootedPointedBipartiteMap.ofRaw R := hR.symm
  obtain ⟨p, hα, hσ, hr, hp⟩ := OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp hSR
  suffices hS : rawMobileGeometry hn T ε S (bdgjsSourceDart S) by
    have he : (rawMobileData S).contourDarts.map p = (rawMobileData R).contourDarts := by
      have hc := (rawMobileDataAux_iso p hα hσ hp (n - 1) true true (rawRootSource S)).2
      rw [rawRootSource_iso p hα hσ hr hp] at hc
      exact hc
    have hs (i : Fin (n - 1)) : p (bdgjsSourceDart S i) = bdgjsSourceDart R i := by
      have h := congrArg (fun ds : List (Fin (2 * (n - 1))) => ds[2 * i.1]?) he
      rw [List.getElem?_map, List.getElem?_eq_getElem (rawContourDart_bound S i),
        List.getElem?_eq_getElem (rawContourDart_bound R i)] at h
      exact Option.some.inj h
    exact rawMobileGeometry_iso hn T ε p hα hσ hr hp _ _ hs hS
  suffices hFaces : ∃ f : InternalVertex T.1.tree ≃ OrbitClass (facePerm S.rotation),
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
        f u = orbit (facePerm S.rotation) (targetDart i)) ∧
      (∀ u, faceDegree (f u) = 2 * outdegree u.1) by
    obtain ⟨f, hf, hd⟩ := hFaces
    rw [show bdgjsSourceDart S = sourceDart from funext (rawContourSource_forward hn T ε)]
    exact rawMobileGeometry_forward_of_faces hn T ε f hf hd
  obtain ⟨f, hf, hd⟩ := forwardFaces_degrees hn T ε
  refine ⟨f, ?_, hd⟩
  intro u
  dsimp only
  rw [hf u]
  congr 2
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (firstChildCorner T u).2).symm

-- Adapted from BGW.RandomMaps.bdgjs_faceDegree.
/-- Face degrees and face incidence project from the full geometry. -/
theorem bdgjs_faceDegree {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    ∃ (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation))
      (v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
      (∀ u, faceDegree (f u) = 2 * outdegree u.1) ∧
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        FaceCorner R.rotation (f u) (v (rightmostLeafProjection T.1 j)).1) := by
  obtain ⟨e, f, v, hsource, hdegree, hdist, hedge, hface, hroot⟩ :=
    bdgjs_geometry hn T ε R hR
  exact ⟨f, v, hdegree, hface⟩


end GrowthFragmentationMartingales.P61.Mobile

end
