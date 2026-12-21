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

/-!
# BDG/JS enumeration for the marked-face count, first part

Local adaptation of the BGW BDG/JS proof. The rotated-map and tree-cell
encodings here expose their computation rules for the marked-face count.
-/

@[expose] public section

noncomputable section
open BGW

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxBase.
/-!
# Labelled mobiles: labelled trees and rotation-system quotients

Local Łukasiewicz bridges and their enumeration, followed by the finite quotient types used
for oriented and unoriented rooted pointed maps.
-/


open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal


namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsCollapseEven_jsExpandEven
  jsExpandEven_jsCollapseEven size_jsCollapseEven size_jsExpandEven)

/-- An integer bridge with steps bounded below by `-1`. -/
structure LabelBridge (k : ℕ) where
  /-- The bridge value at each time from zero through `k`. -/
  value : Fin (k + 1) → ℤ
  start : value 0 = 0
  finish : value (Fin.last k) = 0
  step : ∀ i : Fin k, value i.succ ≥ value i.castSucc - 1

theorem finite_labelBridge_proof (k : ℕ) : Finite (LabelBridge k) := by
  classical
  have lower (b : LabelBridge k) (i : Fin (k + 1)) : -(i.1 : ℤ) ≤ b.value i := by
    induction i using Fin.induction with
    | zero => simp [b.start]
    | succ i ih =>
      have h := b.step i
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have upper (b : LabelBridge k) (i : Fin (k + 1)) :
      b.value i ≤ (k : ℤ) - i.1 := by
    induction i using Fin.reverseInduction with
    | last => simp [b.finish]
    | cast i ih =>
      have h := b.step i
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  let S : Set (Fin (k + 1) → ℤ) := {v | ∀ i, v i ∈ Set.Icc (-(k : ℤ)) k}
  have hS : S.Finite := (Set.Finite.pi' fun _ : Fin (k + 1) =>
    Set.finite_Icc (-(k : ℤ)) k).subset (fun _ h => h)
  let _ := hS.fintype
  let encode : LabelBridge k → S := fun b =>
    ⟨b.value, fun i => ⟨(by have := lower b i; omega), (upper b i).trans (by omega)⟩⟩
  apply Finite.of_injective encode
  intro b c h
  cases b with
  | mk bv bs bf bstep =>
    cases c with
    | mk cv cs cf cstep =>
      simp only [encode] at h
      cases h
      rfl

/-- Finiteness of the local bridge space. -/
noncomputable scoped instance LabelBridge.instFinite (k : ℕ) : Finite (LabelBridge k) :=
  finite_labelBridge_proof k

/-- Finite enumeration of local label choices, in the `LabelBridge` scope. -/
noncomputable scoped instance LabelBridge.instFintype (k : ℕ) : Fintype (LabelBridge k) := by
  classical
  let _ := LabelBridge.instFinite k
  exact Fintype.ofFinite _

def bridgeIncrement {k : ℕ} (b : LabelBridge k) (i : Fin k) : ℕ :=
  Int.toNat (b.value i.succ - b.value i.castSucc + 1)

def bridgeIncrementNat {k : ℕ} (b : LabelBridge k) (j : ℕ) : ℕ :=
  if hj : j < k then bridgeIncrement b ⟨j, hj⟩ else 0

theorem bridgeIncrement_cast {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (bridgeIncrement b i : ℤ) = b.value i.succ - b.value i.castSucc + 1 := by
  apply Int.toNat_of_nonneg
  have h := b.step i
  omega

theorem bridge_value_eq_prefix {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i = (∑ j ∈ Finset.range i.1, (bridgeIncrementNat b j : ℤ)) - i.1 := by
  induction i using Fin.induction with
  | zero => simp [b.start]
  | succ i ih =>
    have hiFin : (⟨i.1, i.isLt⟩ : Fin k) = i := by rfl
    simp only [Fin.val_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      bridgeIncrementNat, i.isLt, dite_eq_left, bridgeIncrement_cast, Fin.val_castSucc,
      hiFin] at *
    omega

def symCountNat {k : ℕ} (s : Sym (Fin k) k) (j : ℕ) : ℕ :=
  if hj : j < k then s.1.count ⟨j, hj⟩ else 0

def labelBridgeSym {k : ℕ} (b : LabelBridge k) : Sym (Fin k) k :=
  ⟨∑ i, Multiset.replicate (bridgeIncrement b i) i, by
    simp only [Multiset.card_sum, Multiset.card_replicate]
    have h := bridge_value_eq_prefix b (Fin.last k)
    simp only [Fin.val_last, b.finish] at h
    have hsum : ∑ i ∈ Finset.range k, (bridgeIncrementNat b i : ℤ) = k := by omega
    calc
      ∑ i : Fin k, bridgeIncrement b i = ∑ i : Fin k, bridgeIncrementNat b i.1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [bridgeIncrementNat, i.isLt]
      _ = ∑ i ∈ Finset.range k, bridgeIncrementNat b i :=
        Fin.sum_univ_eq_sum_range (fun i => bridgeIncrementNat b i) k
      _ = k := by exact_mod_cast hsum⟩

theorem count_labelBridgeSym {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (labelBridgeSym b).1.count i = bridgeIncrement b i := by
  classical
  change (Multiset.count i (∑ j, Multiset.replicate (bridgeIncrement b j) j)) = _
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate]

def labelBridgeOfSym {k : ℕ} (s : Sym (Fin k) k) : LabelBridge k where
  value i := (∑ j ∈ Finset.range i.1, (symCountNat s j : ℤ)) - i.1
  start := by simp
  finish := by
    simp only [Fin.val_last, sub_eq_zero]
    norm_cast
    calc
      ∑ j ∈ Finset.range k, symCountNat s j = ∑ j : Fin k, symCountNat s j.1 :=
        (Fin.sum_univ_eq_sum_range (fun j => symCountNat s j) k).symm
      _ = ∑ j : Fin k, s.1.count j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [symCountNat, i.isLt]
      _ = s.1.card := Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)
      _ = k := s.2
  step i := by
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one]
    have hi : symCountNat s i.1 = s.1.count i := by simp [symCountNat, i.isLt]
    rw [hi]
    omega

theorem labelBridge_ext_values {k : ℕ} {b c : LabelBridge k}
    (h : b.value = c.value) : b = c := by
  cases b
  cases c
  cases h
  rfl

def labelBridgeSymEquiv (k : ℕ) : LabelBridge k ≃ Sym (Fin k) k where
  toFun := labelBridgeSym
  invFun := labelBridgeOfSym
  left_inv b := by
    have hv : (labelBridgeOfSym (labelBridgeSym b)).value = b.value := by
      funext i
      have hvalue (j : ℕ) : symCountNat (labelBridgeSym b) j = bridgeIncrementNat b j := by
        simp only [symCountNat, bridgeIncrementNat]
        split_ifs with hj
        · rw [count_labelBridgeSym]
        · rfl
      simp only [labelBridgeOfSym, hvalue]
      exact (bridge_value_eq_prefix b i).symm
    exact labelBridge_ext_values hv
  right_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    rw [count_labelBridgeSym]
    change Int.toNat ((labelBridgeOfSym s).value i.succ -
      (labelBridgeOfSym s).value i.castSucc + 1) = s.1.count i
    rw [show (labelBridgeOfSym s).value i.succ - (labelBridgeOfSym s).value i.castSucc + 1 =
        (s.1.count i : ℤ) by
      simp only [labelBridgeOfSym, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
        Nat.cast_add, Nat.cast_one]
      have hi : symCountNat s i.1 = s.1.count i := by simp [symCountNat, i.isLt]
      rw [hi]
      omega]
    exact Int.toNat_natCast _

/-- The local bridge count is the binomial factor in [KortchemskiMarzouk2021]. -/
theorem card_labelBridge {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (LabelBridge k) = Nat.choose (2 * k - 1) (k - 1) := by
  classical
  let _ := LabelBridge.instFintype k
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (labelBridgeSymEquiv k),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [← Nat.choose_symm (show k ≤ k + k - 1 by omega)]
  have he : k + k - 1 = k + (k - 1) := by omega
  rw [he, Nat.add_sub_cancel_left]
  congr 1
  omega

/-- The zero bridge, also witnessing nonemptiness in length zero. -/
def LabelBridge.zero (k : ℕ) : LabelBridge k where
  value := fun _ => 0
  start := rfl
  finish := rfl
  step := fun _ => by omega

/-- The zero bridge witnesses nonemptiness. -/
instance LabelBridge.instNonempty (k : ℕ) : Nonempty (LabelBridge k) :=
  ⟨LabelBridge.zero k⟩

theorem fringe_isSome {t : PlaneTree} (u : t.Vertex) :
    (t.fringe? u.1).isSome := by
  exact Option.isSome_iff_exists.mpr u.2

/-- The fringe subtree obtained from a valid address, not an arbitrary choice. -/
def subtree {t : PlaneTree} (u : t.Vertex) : PlaneTree :=
  (t.fringe? u.1).get (fringe_isSome u)

/-- Lookup characterization of `subtree`. -/
theorem fringe_subtree {t : PlaneTree} (u : t.Vertex) :
    t.fringe? u.1 = some (subtree u) := by
  exact Option.some_get (fringe_isSome u) |>.symm

-- Adapted from BGW.RandomMaps.outdegree.
/-- Outdegree at a valid address. -/
def outdegree {t : PlaneTree} (u : t.Vertex) : ℕ := (subtree u).rootDegree

/-- The `i`th ordered child of a valid vertex. -/
def childVertex {t : PlaneTree} (u : t.Vertex) (i : Fin (outdegree u)) : t.Vertex :=
  ⟨u.1 ++ [i.1], (isVertex_append_singleton_iff (fringe_subtree u) i.1).2 i.2⟩

/-- A root-zero well-labelled plane tree in the ordered-child convention. -/
structure WellLabelledPlaneTree where
  /-- The underlying plane tree. -/
  tree : PlaneTree
  /-- The integer label at each vertex. -/
  label : tree.Vertex → ℤ
  label_root : label ⟨[], isVertex_nil tree⟩ = 0
  label_first : ∀ (u : tree.Vertex) (h : 0 < outdegree u),
    label (childVertex u ⟨0, h⟩) ≥ label u - 1
  label_step : ∀ (u : tree.Vertex) (i : ℕ) (hi : i + 1 < outdegree u),
    label (childVertex u ⟨i + 1, hi⟩) ≥
      label (childVertex u ⟨i, by omega⟩) - 1
  label_last : ∀ (u : tree.Vertex) (h : 0 < outdegree u),
    label (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = label u

/-- A leaf of the underlying plane tree. -/
abbrev LeafVertex (t : PlaneTree) := {u : t.Vertex // t.IsLeaf u.1}

/-- An internal vertex of the underlying plane tree. -/
abbrev InternalVertex (t : PlaneTree) := {u : t.Vertex // 0 < outdegree u}

def labelBridgeValues (L : WellLabelledPlaneTree) (u : InternalVertex L.tree) :
    Fin (outdegree u.1 + 1) → ℤ :=
  fun i => if hi : i.1 = 0 then 0 else
    L.label (childVertex u.1 ⟨i.1 - 1, by omega⟩) - L.label u.1

theorem labelBridgeValues_start (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : labelBridgeValues L u 0 = 0 := by
  simp [labelBridgeValues]

theorem labelBridgeValues_finish (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : labelBridgeValues L u (Fin.last _) = 0 := by
  simpa [labelBridgeValues, show outdegree u.1 ≠ 0 by omega] using
    congrArg (fun v => v - L.label u.1) (L.label_last u.1 u.2)

theorem labelBridgeValues_step (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) (i : Fin (outdegree u.1)) :
    labelBridgeValues L u i.succ ≥ labelBridgeValues L u i.castSucc - 1 := by
  by_cases hi : i.1 = 0
  · have hidx : i = ⟨0, u.2⟩ := Fin.ext hi
    subst i
    simpa [labelBridgeValues] using L.label_first u.1 u.2
  · have hstep := L.label_step u.1 (i.1 - 1) (by omega)
    simp only [labelBridgeValues, Fin.val_succ, Fin.val_castSucc, hi,
      Nat.add_one_ne_zero, not_false_eq_true, dite_eq_right]
    have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (outdegree u.1)) =
        ⟨i.1 - 1 + 1, by omega⟩ := by
      apply Fin.ext
      simp
      omega
    rw [hidx]
    omega

/-- The local label bridge, constructed directly from its parent-relative values. -/
def labelBridgeAt (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : LabelBridge (outdegree u.1) where
  value := labelBridgeValues L u
  start := labelBridgeValues_start L u
  finish := labelBridgeValues_finish L u
  step := labelBridgeValues_step L u

/-- At zero the local bridge is zero; at a successor it is child label minus parent label. -/
theorem labelBridgeAt_value (L : WellLabelledPlaneTree) (u : InternalVertex L.tree) :
    (labelBridgeAt L u).value 0 = 0 ∧
      ∀ i : Fin (outdegree u.1), (labelBridgeAt L u).value i.succ =
        L.label (childVertex u.1 i) - L.label u.1 := by
  refine ⟨labelBridgeValues_start L u, fun i => ?_⟩
  simp only [labelBridgeAt, labelBridgeValues, Fin.val_succ, Nat.add_one_ne_zero,
    not_false_eq_true, dite_eq_right, Nat.add_sub_cancel]

noncomputable def labelRange (L : WellLabelledPlaneTree) : Finset ℤ :=
  Finset.univ.image L.label

theorem labelRange_nonempty (L : WellLabelledPlaneTree) : (labelRange L).Nonempty := by
  let u : L.tree.Vertex := ⟨[], isVertex_nil L.tree⟩
  exact ⟨L.label u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩

/-- The minimum label on all valid vertices. -/
noncomputable def minLabel (L : WellLabelledPlaneTree) : ℤ :=
  (labelRange L).min' (labelRange_nonempty L)

/-- Shift the minimum label to `1`; the distinguished point has shifted label zero. -/
def shiftedLabel (L : WellLabelledPlaneTree) (u : L.tree.Vertex) : ℤ :=
  L.label u + 1 - minLabel L

/-- A fixed size-and-leaf cell of well-labelled trees. -/
abbrev LabelledMobileCell (n K : ℕ) :=
  {L : WellLabelledPlaneTree // L.tree.size = n ∧ L.tree.degreeCount 0 = K}

/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)

/-- The orbit containing a chosen dart. -/
def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d

theorem orbitMap_sameCycle {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) {a b : D}
    (hab : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨i, hi⟩ := hab
  refine ⟨i, ?_⟩
  have he (j : ℤ) (d : D) : e ((f ^ j) d) = (g ^ j) (e d) := by
    induction j using Int.induction_on generalizing d with
    | zero => rfl
    | succ j ih =>
      simpa only [zpow_add_one, Equiv.Perm.mul_apply, h d] using ih (f d)
    | pred j ih =>
      have hi : e (f⁻¹ d) = g⁻¹ (e d) := by
        apply g.injective
        rw [← h]
        simp
      simpa only [zpow_sub_one, Equiv.Perm.mul_apply, hi] using ih (f⁻¹ d)
  rw [← he, hi]

def orbitMap {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f → OrbitClass g :=
  Quotient.map (fun d => e d) (fun _ _ hab => orbitMap_sameCycle e h hab)

/-- Reachability by a finite word in `α`, `σ`, and their inverses. -/
def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)

/-- A connected bipartite genus-zero rotation system on `2m` darts. -/
structure BDGJSRotationSystem (m : ℕ) where
  /-- The fixed-point-free involution pairing the two darts of each edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- The cyclic permutation of darts around vertices. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  bipartite : ∃ c : Fin (2 * m) → Bool,
    (∀ d, c (edge d) = !c d) ∧ ∀ d, c (vertex d) = c d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2

/-- The face permutation, applying `α` first and then `σ`. -/
def facePerm {m : ℕ} (R : BDGJSRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex

/-- A raw oriented rooted map before choosing a point. -/
structure RawOrientedRootedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The distinguished oriented root dart. -/
  rootDart : Fin (2 * m)

/-- A raw un-oriented rooted and pointed map before quotienting. -/
structure RawRootedPointedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The un-oriented root edge, represented by a dart orbit. -/
  rootEdge : OrbitClass rotation.edge
  /-- The distinguished vertex orbit. -/
  point : OrbitClass rotation.vertex

/-- A raw oriented rooted and pointed map before quotienting. -/
structure RawOrientedPointedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The distinguished oriented root dart. -/
  rootDart : Fin (2 * m)
  /-- The distinguished vertex orbit. -/
  point : OrbitClass rotation.vertex

/-- Forget the chosen root dart but retain its `α`-orbit. -/
def RawOrientedPointedMap.forget {m : ℕ} (R : RawOrientedPointedMap m) :
    RawRootedPointedMap m where
  rotation := R.rotation
  rootEdge := orbit R.rotation.edge R.rootDart
  point := R.point

/-- Reverse the chosen root dart. -/
def RawOrientedPointedMap.reverse {m : ℕ} (R : RawOrientedPointedMap m) :
    RawOrientedPointedMap m where
  rotation := R.rotation
  rootDart := R.rotation.edge R.rootDart
  point := R.point

/-- Forget only the point. -/
def RawOrientedPointedMap.forgetPoint {m : ℕ} (R : RawOrientedPointedMap m) :
    RawOrientedRootedMap m where
  rotation := R.rotation
  rootDart := R.rootDart

theorem orbitMap_refl {D : Type*} {f : Equiv.Perm D} (x : OrbitClass f) :
    orbitMap (f := f) (g := f) (Equiv.refl D) (fun _ => rfl) x = x := by
  induction x using Quotient.inductionOn with
  | _ d => rfl

theorem orbitMap_trans {D E F : Type*}
    {f : Equiv.Perm D} {g : Equiv.Perm E} {h : Equiv.Perm F}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (e' : E ≃ F) (he' : ∀ d, e' (g d) = h (e' d)) (x : OrbitClass f) :
    orbitMap e' he' (orbitMap e he x) =
      orbitMap (e.trans e') (fun d => by
        simp only [Equiv.trans_apply]
        rw [← he', ← he]) x := by
  induction x using Quotient.inductionOn with
  | _ d => rfl

theorem orbitMap_symm {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (he' : ∀ d, e.symm (g d) = f (e.symm d)) (x : OrbitClass f) :
    orbitMap e.symm he' (orbitMap e he x) = x := by
  rw [orbitMap_trans]
  induction x using Quotient.inductionOn with
  | _ d => apply Quotient.sound; simp

/-- Isomorphism preserving rotations, the root edge, and the point. -/
def RawRootedMapIso {m : ℕ} (R S : RawRootedPointedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    orbitMap e _hα R.rootEdge = S.rootEdge ∧ orbitMap e hσ R.point = S.point

theorem rawRootedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawRootedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, orbitMap_refl _, orbitMap_refl _⟩
  · rintro R S ⟨e, hα, hσ, hr, hp⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    refine ⟨e.symm, hα', hσ', ?_, ?_⟩
    · rw [← hr]
      exact orbitMap_symm e hα hα' R.rootEdge
    · rw [← hp]
      exact orbitMap_symm e hσ hσ' R.point
  · rintro R S T ⟨e, hα, hσ, hr, hp⟩ ⟨e', hα', hσ', hr', hp'⟩
    refine ⟨e.trans e', ?_, ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · rw [← orbitMap_trans e hα e' hα', hr, hr']
    · rw [← orbitMap_trans e hσ e' hσ', hp, hp']

def rootedMapSetoid (m : ℕ) : Setoid (RawRootedPointedMap m) where
  r := RawRootedMapIso
  iseqv := rawRootedMapIso_equivalence m

/-- An un-oriented rooted pointed bipartite planar map with `m` edges. -/
def RootedPointedBipartiteMap (m : ℕ) := Quotient (rootedMapSetoid m)


namespace RootedPointedBipartiteMap

/-- Include a raw rooted pointed map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawRootedPointedMap m) : RootedPointedBipartiteMap m := Quotient.mk _ R

/-- Equality of raw quotient images is exactly rooted pointed isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawRootedPointedMap m} :
    ofRaw R = ofRaw S ↔ RawRootedMapIso R S := by
  exact Quotient.eq

/-- Eliminate a quotient map using invariance under rooted pointed isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawRootedPointedMap m → α)
    (h : ∀ R S, RawRootedMapIso R S → f R = f S) : RootedPointedBipartiteMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Eliminating a raw quotient representative computes on that representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawRootedPointedMap m → α)
    (h : ∀ R S, RawRootedMapIso R S → f R = f S) (R : RawRootedPointedMap m) :
    RootedPointedBipartiteMap.elim f h (ofRaw R) = f R := by
  unfold RootedPointedBipartiteMap.elim RootedPointedBipartiteMap.ofRaw
  apply Quotient.lift_mk

/-- A rooted pointed isomorphism in terms of commuting darts and marked orbits. -/
theorem rawRootedMapIso_iff {m : ℕ} {R S : RawRootedPointedMap m} :
    RawRootedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      (∀ ⦃d⦄, orbit R.rotation.edge d = R.rootEdge →
        orbit S.rotation.edge (e d) = S.rootEdge) ∧
      (∀ ⦃d⦄, orbit R.rotation.vertex d = R.point →
        orbit S.rotation.vertex (e d) = S.point) := by
  constructor
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, ?_, ?_⟩
    · intro d hd
      rw [← hd] at hr
      exact hr
    · intro d hd
      rw [← hd] at hp
      exact hp
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, ?_, ?_⟩
    · obtain ⟨d, hd⟩ := Quotient.exists_rep R.rootEdge
      rw [← hd]
      exact hr hd
    · obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
      rw [← hd]
      exact hp hd

end RootedPointedBipartiteMap

/-- Isomorphism preserving rotations, the root dart, and the point. -/
def RawOrientedMapIso {m : ℕ} (R S : RawOrientedPointedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart ∧ orbitMap e hσ R.point = S.point

theorem rawOrientedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawOrientedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl, orbitMap_refl _⟩
  · rintro R S ⟨e, hα, hσ, hr, hp⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    refine ⟨e.symm, hα', hσ', by apply e.injective; simpa using hr.symm, ?_⟩
    rw [← hp]
    exact orbitMap_symm e hσ hσ' R.point
  · rintro R S T ⟨e, hα, hσ, hr, hp⟩ ⟨e', hα', hσ', hr', hp'⟩
    refine ⟨e.trans e', ?_, ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · simp only [Equiv.trans_apply, hr, hr']
    · rw [← orbitMap_trans e hσ e' hσ', hp, hp']

def orientedMapSetoid (m : ℕ) : Setoid (RawOrientedPointedMap m) where
  r := RawOrientedMapIso
  iseqv := rawOrientedMapIso_equivalence m

/-- An oriented rooted pointed bipartite planar map with `m` edges. -/
def OrientedRootedPointedBipartiteMap (m : ℕ) := Quotient (orientedMapSetoid m)


namespace OrientedRootedPointedBipartiteMap

/-- Include a raw oriented pointed map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawOrientedPointedMap m) : OrientedRootedPointedBipartiteMap m :=
  Quotient.mk _ R

/-- Every oriented pointed quotient map has a raw representative. -/
theorem ofRaw_surjective {m : ℕ} : Function.Surjective (@ofRaw m) := by
  intro M
  induction M using Quotient.inductionOn with
  | _ R => exact ⟨R, rfl⟩

/-- Equality of raw quotient images is exactly oriented pointed isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawOrientedPointedMap m} :
    ofRaw R = ofRaw S ↔ RawOrientedMapIso R S := by
  exact Quotient.eq

/-- Eliminate a quotient map using invariance under oriented pointed isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawOrientedPointedMap m → α)
    (h : ∀ R S, RawOrientedMapIso R S → f R = f S) :
    OrientedRootedPointedBipartiteMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Eliminating a raw quotient representative computes on that representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawOrientedPointedMap m → α)
    (h : ∀ R S, RawOrientedMapIso R S → f R = f S) (R : RawOrientedPointedMap m) :
    OrientedRootedPointedBipartiteMap.elim f h (ofRaw R) = f R := by
  unfold OrientedRootedPointedBipartiteMap.elim OrientedRootedPointedBipartiteMap.ofRaw
  apply Quotient.lift_mk

/-- An oriented pointed isomorphism in terms of commuting darts and the marked orbit. -/
theorem rawOrientedMapIso_iff {m : ℕ} {R S : RawOrientedPointedMap m} :
    RawOrientedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart ∧
      (∀ ⦃d⦄, orbit R.rotation.vertex d = R.point →
        orbit S.rotation.vertex (e d) = S.point) := by
  constructor
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, hr, ?_⟩
    intro d hd
    rw [← hd] at hp
    exact hp
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, hr, ?_⟩
    obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
    rw [← hd]
    exact hp hd

end OrientedRootedPointedBipartiteMap

/-- Isomorphism preserving rotations and the root dart before pointing. -/
def RawOrientedRootedMapIso {m : ℕ} (R S : RawOrientedRootedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart

theorem rawOrientedRootedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawOrientedRootedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  · rintro R S ⟨e, hα, hσ, hr⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    exact ⟨e.symm, hα', hσ', by apply e.injective; simpa using hr.symm⟩
  · rintro R S T ⟨e, hα, hσ, hr⟩ ⟨e', hα', hσ', hr'⟩
    refine ⟨e.trans e', ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · simp only [Equiv.trans_apply, hr, hr']

def orientedRootedMapSetoid (m : ℕ) : Setoid (RawOrientedRootedMap m) where
  r := RawOrientedRootedMapIso
  iseqv := rawOrientedRootedMapIso_equivalence m

/-- An oriented rooted bipartite planar map before pointing. -/
def OrientedRootedBipartiteMap (m : ℕ) := Quotient (orientedRootedMapSetoid m)


namespace OrientedRootedBipartiteMap

/-- Include a raw oriented rooted map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawOrientedRootedMap m) : OrientedRootedBipartiteMap m :=
  Quotient.mk _ R

/-- Equality of raw quotient images is exactly oriented rooted isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    ofRaw R = ofRaw S ↔ RawOrientedRootedMapIso R S := by
  exact Quotient.eq

/-- Eliminate a quotient map using invariance under oriented rooted isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawOrientedRootedMap m → α)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) :
    OrientedRootedBipartiteMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Eliminating a raw quotient representative computes on that representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawOrientedRootedMap m → α)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) (R : RawOrientedRootedMap m) :
    OrientedRootedBipartiteMap.elim f h (ofRaw R) = f R := by
  unfold OrientedRootedBipartiteMap.elim OrientedRootedBipartiteMap.ofRaw
  apply Quotient.lift_mk

/-- An oriented rooted isomorphism in terms of commuting darts and the root. -/
theorem rawOrientedRootedMapIso_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    RawOrientedRootedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart := by
  constructor
  · rintro ⟨e, hα, hσ, hr⟩
    exact ⟨e, hα, hσ, hr⟩
  · rintro ⟨e, hα, hσ, hr⟩
    exact ⟨e, hα, hσ, hr⟩

end OrientedRootedBipartiteMap

theorem rawMapIso_of_rawOrientedMapIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawRootedMapIso R.forget S.forget := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  refine ⟨e, hα, hσ, ?_, hp⟩
  change orbit S.rotation.edge (e R.rootDart) = orbit S.rotation.edge S.rootDart
  rw [hr]

/-- Forget the root orientation on a quotient map. -/
def forgetRootOrientation {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    RootedPointedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => RootedPointedBipartiteMap.ofRaw R.forget)
    (fun _ _ h => RootedPointedBipartiteMap.ofRaw_eq_iff.mpr (rawMapIso_of_rawOrientedMapIso h)) M

theorem rawOrientedMapIso_reverse {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawOrientedMapIso R.reverse S.reverse := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  refine ⟨e, hα, hσ, ?_, hp⟩
  change e (R.rotation.edge R.rootDart) = S.rotation.edge S.rootDart
  rw [hα, hr]

/-- Reverse the root orientation on a quotient map. -/
def reverseRootOrientation {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    OrientedRootedPointedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => OrientedRootedPointedBipartiteMap.ofRaw R.reverse)
    (fun _ _ h =>
      OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr (rawOrientedMapIso_reverse h)) M

theorem rawOrientedRootedMapIso_forgetPoint {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawOrientedRootedMapIso R.forgetPoint S.forgetPoint := by
  obtain ⟨e, hα, hσ, hr, _⟩ := h
  exact ⟨e, hα, hσ, hr⟩

/-- Forget the point on an oriented rooted pointed map. -/
def forgetPoint {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    OrientedRootedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => OrientedRootedBipartiteMap.ofRaw R.forgetPoint)
    (fun _ _ h =>
      OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr (rawOrientedRootedMapIso_forgetPoint h)) M

/-- Both oriented roots above an un-oriented pointed map. -/
def rootOrientations {m : ℕ} (M : RootedPointedBipartiteMap m) :
    Set (OrientedRootedPointedBipartiteMap m) :=
  {O | forgetRootOrientation O = M}

/-- Reversal is an involution. -/
theorem reverseRootOrientation_reverseRootOrientation {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    reverseRootOrientation (reverseRootOrientation M) = M := by
  induction M using Quotient.inductionOn with
  | _ R =>
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    exact R.rotation.edge_involutive R.rootDart

/-- Reversal leaves the un-oriented root edge and point unchanged. -/
theorem forgetRootOrientation_reverseRootOrientation {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    forgetRootOrientation (reverseRootOrientation M) = forgetRootOrientation M := by
  induction M using Quotient.inductionOn with
  | _ R =>
    apply RootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    change orbit R.rotation.edge (R.rotation.edge R.rootDart) = orbit R.rotation.edge R.rootDart
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl R.rotation.edge R.rootDart))

noncomputable def rawVertexCount {m : ℕ} (R : BDGJSRotationSystem m) : ℕ :=
  Nat.card (OrbitClass R.vertex)

theorem natCard_orbit_eq_of_equiv {D : Type*}
    {f g : Equiv.Perm D} (e : D ≃ D) (h : ∀ d, e (f d) = g (e d)) :
    Nat.card (OrbitClass f) = Nat.card (OrbitClass g) := by
  have h' : ∀ d, e.symm (g d) = f (e.symm d) := by
    intro d
    apply e.injective
    simpa using (h (e.symm d)).symm
  let E : OrbitClass f ≃ OrbitClass g :=
    { toFun := orbitMap e h
      invFun := orbitMap e.symm h'
      left_inv := orbitMap_symm e h h'
      right_inv := orbitMap_symm e.symm h' h }
  exact Nat.card_congr E

theorem rawVertexCount_orientedIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : rawVertexCount R.rotation = rawVertexCount S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact natCard_orbit_eq_of_equiv e hσ

theorem rawVertexCount_rootedIso {m : ℕ} {R S : RawRootedPointedMap m}
    (h : RawRootedMapIso R S) : rawVertexCount R.rotation = rawVertexCount S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact natCard_orbit_eq_of_equiv e hσ

theorem rawVertexCount_orientedRootedIso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : rawVertexCount R.rotation = rawVertexCount S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact natCard_orbit_eq_of_equiv e hσ

-- Adapted from BGW.RandomMaps.orientedVertexCount.
/-- Number of vertex orbits in an oriented pointed map. -/
noncomputable def orientedVertexCount {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → ℕ :=
  OrientedRootedPointedBipartiteMap.elim (fun R => rawVertexCount R.rotation)
    (fun _ _ => rawVertexCount_orientedIso)

/-- Number of vertex orbits in an un-oriented pointed map. -/
noncomputable def rootedVertexCount {m : ℕ} :
    RootedPointedBipartiteMap m → ℕ :=
  RootedPointedBipartiteMap.elim (fun R => rawVertexCount R.rotation)
    (fun _ _ => rawVertexCount_rootedIso)

/-- Number of vertex orbits in an oriented rooted map before pointing. -/
noncomputable def unpointedVertexCount {m : ℕ} :
    OrientedRootedBipartiteMap m → ℕ :=
  OrientedRootedBipartiteMap.elim (fun R => rawVertexCount R.rotation)
    (fun _ _ => rawVertexCount_orientedRootedIso)

/-- A size-and-vertex cell of un-oriented rooted pointed maps. -/
abbrev RootedPointedMapCell (n K : ℕ) :=
  {M : RootedPointedBipartiteMap (n - 1) // rootedVertexCount M = K + 1}

/-- A size-and-vertex cell of oriented rooted pointed maps. -/
abbrev OrientedPointedMapCell (n K : ℕ) :=
  {M : OrientedRootedPointedBipartiteMap (n - 1) // orientedVertexCount M = K + 1}

/-- A size-and-vertex cell of oriented rooted maps before pointing. -/
abbrev OrientedRootedMapCell (n K : ℕ) :=
  {M : OrientedRootedBipartiteMap (n - 1) // unpointedVertexCount M = K + 1}

theorem finite_rawRootedPointedMap (m : ℕ) : Finite (RawRootedPointedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h
      have he := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      cases R
      cases S
      cases he
      cases hv
      rfl)
  let E : RawRootedPointedMap m ≃
      Σ R : BDGJSRotationSystem m, OrbitClass R.edge × OrbitClass R.vertex :=
    { toFun := fun R => ⟨R.rotation, R.rootEdge, R.point⟩
      invFun := fun x => { rotation := x.1, rootEdge := x.2.1, point := x.2.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

theorem finite_rawOrientedPointedMap (m : ℕ) : Finite (RawOrientedPointedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h
      have he := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      cases R
      cases S
      cases he
      cases hv
      rfl)
  let E : RawOrientedPointedMap m ≃
      Σ R : BDGJSRotationSystem m, Fin (2 * m) × OrbitClass R.vertex :=
    { toFun := fun R => ⟨R.rotation, R.rootDart, R.point⟩
      invFun := fun x => { rotation := x.1, rootDart := x.2.1, point := x.2.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

theorem finite_rawOrientedRootedMap (m : ℕ) : Finite (RawOrientedRootedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h
      have he := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      cases R
      cases S
      cases he
      cases hv
      rfl)
  let E : RawOrientedRootedMap m ≃ BDGJSRotationSystem m × Fin (2 * m) :=
    { toFun := fun R => (R.rotation, R.rootDart)
      invFun := fun x => { rotation := x.1, rootDart := x.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

/-- Finiteness of the rooted pointed quotient. -/
noncomputable scoped instance RootedPointedBipartiteMap.instFinite (m : ℕ) :
    Finite (RootedPointedBipartiteMap m) := by
  let _ := finite_rawRootedPointedMap m
  exact Quotient.finite _

/-- Finiteness of the oriented pointed quotient. -/
noncomputable scoped instance OrientedRootedPointedBipartiteMap.instFinite (m : ℕ) :
    Finite (OrientedRootedPointedBipartiteMap m) := by
  let _ := finite_rawOrientedPointedMap m
  exact Quotient.finite _

/-- Finiteness of the oriented rooted quotient. -/
noncomputable scoped instance OrientedRootedBipartiteMap.instFinite (m : ℕ) :
    Finite (OrientedRootedBipartiteMap m) := by
  let _ := finite_rawOrientedRootedMap m
  exact Quotient.finite _

theorem finite_orientedPointedMapCell (n K : ℕ) :
    Finite (OrientedPointedMapCell n K) := by
  let _ := OrientedRootedPointedBipartiteMap.instFinite (n - 1)
  infer_instance

/-- The fixed size-and-vertex cell is finite. -/
noncomputable scoped instance OrientedPointedMapCell.instFinite (n K : ℕ) :
    Finite (OrientedPointedMapCell n K) := finite_orientedPointedMapCell n K

/-- Finite enumeration of the fixed size-and-vertex cell. -/
noncomputable scoped instance OrientedPointedMapCell.instFintype (n K : ℕ) :
    Fintype (OrientedPointedMapCell n K) := by
  letI := OrientedPointedMapCell.instFinite n K
  exact Fintype.ofFinite _

theorem finite_rootedPointedMapCell (n K : ℕ) : Finite (RootedPointedMapCell n K) := by
  let _ := RootedPointedBipartiteMap.instFinite (n - 1)
  infer_instance

/-- The fixed size-and-vertex cell is finite. -/
noncomputable scoped instance RootedPointedMapCell.instFinite (n K : ℕ) :
    Finite (RootedPointedMapCell n K) := finite_rootedPointedMapCell n K

/-- Finite enumeration of the fixed size-and-vertex cell. -/
noncomputable scoped instance RootedPointedMapCell.instFintype (n K : ℕ) :
    Fintype (RootedPointedMapCell n K) := by
  letI := RootedPointedMapCell.instFinite n K
  exact Fintype.ofFinite _

theorem finite_orientedRootedMapCell (n K : ℕ) : Finite (OrientedRootedMapCell n K) := by
  let _ := OrientedRootedBipartiteMap.instFinite (n - 1)
  infer_instance

/-- The fixed size-and-vertex cell is finite. -/
noncomputable scoped instance OrientedRootedMapCell.instFinite (n K : ℕ) :
    Finite (OrientedRootedMapCell n K) := finite_orientedRootedMapCell n K

/-- Finite enumeration of the fixed size-and-vertex cell. -/
noncomputable scoped instance OrientedRootedMapCell.instFintype (n K : ℕ) :
    Fintype (OrientedRootedMapCell n K) := by
  letI := OrientedRootedMapCell.instFinite n K
  exact Fintype.ofFinite _

/-- A labelled tree together with the external root-orientation sign. -/
abbrev OrientedLabelledMobileCell (n K : ℕ) := LabelledMobileCell n K × Bool

open scoped LabelBridge OrientedPointedMapCell
  RootedPointedMapCell OrientedRootedMapCell RootedPointedBipartiteMap
  OrientedRootedPointedBipartiteMap OrientedRootedBipartiteMap

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxJS.
/-!
# Janson–Stefánsson address transport for labelled mobiles

The private address recursion and its validity, inverse and leaf lemmas are adapted from
`BGW.Looptrees.CactusAux` and use the same Janson–Stefánsson collapse.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (appendLastChild jsChain jsCollapseEven jsCollapseOdd
  jsCollapseEven_node jsCollapseOdd_node size_jsCollapseEven)

namespace GrowthFragmentationMartingales.P61.Mobile

/-- Recursive even/odd address maps for the direct JS collapse. The natural-number component is
the source root degree. Both address maps use `[]` as the fallback for a failed child lookup.
An even step appends this fallback to the accumulated prefix, retaining that prefix. -/
def jsAddressData : PlaneTree →
    ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ)) :=
  PlaneTree.fold fun rs =>
    (rs.length,
      (fun u =>
        match u with
        | [] => rs.map (fun r => r.1)
        | i :: u =>
            (rs.take i).map (fun r => r.1) ++
              ((rs[i]?).map (fun r => r.2.2 u)).getD [],
       fun u =>
        match u with
        | [] => []
        | i :: u =>
            ((rs[i]?).map (fun r => i :: r.2.1 u)).getD []))

/-- The even component of the recursive JS address map, on addresses without a validity
bundle. -/
def jsEvenAddress (t : PlaneTree) (u : List ℕ) : List ℕ := (jsAddressData t).2.1 u

def jsOddAddress (t : PlaneTree) (u : List ℕ) : List ℕ :=
  (jsAddressData t).2.2 u

theorem jsAddressData_rootDegree (t : PlaneTree) :
    (jsAddressData t).1 = t.rootDegree := by
  cases t with
  | node ts => simp [jsAddressData, PlaneTree.rootDegree]

theorem map_jsAddressData_rootDegree (ts : List PlaneTree) :
    (ts.map jsAddressData).map (fun r => r.1) = ts.map PlaneTree.rootDegree := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact jsAddressData_rootDegree a

theorem jsEvenAddress_node_nil (ts : List PlaneTree) :
    jsEvenAddress (PlaneTree.node ts) [] = ts.map PlaneTree.rootDegree := by
  rw [jsEvenAddress, jsAddressData, PlaneTree.fold_node]
  dsimp only
  exact map_jsAddressData_rootDegree ts

theorem jsEvenAddress_node_cons (ts : List PlaneTree) (i : ℕ) (u : List ℕ) :
    jsEvenAddress (PlaneTree.node ts) (i :: u) =
      (ts.take i).map PlaneTree.rootDegree ++
        (match ts[i]? with
        | some s => jsOddAddress s u
        | none => []) := by
  rw [jsEvenAddress, jsAddressData, PlaneTree.fold_node]
  dsimp only
  change ((ts.map jsAddressData).take i).map (fun r => r.1) ++
    (((ts.map jsAddressData)[i]?).map (fun r => r.2.2 u)).getD [] = _
  have hpre : ((ts.map jsAddressData).take i).map (fun r => r.1) =
      (ts.take i).map PlaneTree.rootDegree := by
    rw [← List.map_take]
    exact map_jsAddressData_rootDegree _
  rw [List.getElem?_map]
  cases hsi : ts[i]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    simpa only [List.append_nil] using congrArg (fun l => l ++ []) hpre
  | some s =>
    simp only [Option.map_some, Option.getD_some]
    change _ ++ (jsAddressData s).2.2 u = _ ++ jsOddAddress s u
    rw [hpre]
    rfl

theorem jsOddAddress_node_nil (ts : List PlaneTree) :
    jsOddAddress (PlaneTree.node ts) [] = [] := by
  rw [jsOddAddress, jsAddressData, PlaneTree.fold_node]

theorem jsOddAddress_nil (t : PlaneTree) : jsOddAddress t [] = [] := by
  cases t with
  | node ts => exact jsOddAddress_node_nil ts

theorem jsOddAddress_node_cons (ts : List PlaneTree) (i : ℕ) (u : List ℕ) :
    jsOddAddress (PlaneTree.node ts) (i :: u) =
      match ts[i]? with
      | some s => i :: jsEvenAddress s u
      | none => [] := by
  rw [jsOddAddress, jsAddressData, PlaneTree.fold_node]
  dsimp only
  rw [List.getElem?_map]
  cases ts[i]? <;> rfl

def jsInvLift : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

def jsEvenInvChain : List (ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ))) →
    List ℕ → List ℕ
  | [], _ => []
  | _ :: _, [] => [0]
  | r :: rs, i :: u =>
    if i < r.1 then 0 :: r.2.2 (i :: u)
    else if i = r.1 then
      match rs with
      | [] => []
      | _ => jsInvLift (jsEvenInvChain rs u)
    else []

def jsInvData : PlaneTree →
    ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ)) :=
  PlaneTree.fold fun rs =>
    (rs.length,
      (fun u => jsEvenInvChain rs u,
       fun u =>
        match u with
        | [] => []
        | i :: u =>
            ((rs[i]?).map (fun r => i :: r.2.1 u)).getD []))

theorem rootDegree_jsInvData (t : PlaneTree) :
    (jsInvData t).1 = t.rootDegree := by
  cases t with
  | node ts => simp [jsInvData, PlaneTree.rootDegree]

def jsEvenInv (t : PlaneTree) (u : List ℕ) : List ℕ := (jsInvData t).2.1 u
def jsOddInv (t : PlaneTree) (u : List ℕ) : List ℕ := (jsInvData t).2.2 u

section Collapse

variable {appendLastChild : PlaneTree → PlaneTree → PlaneTree}
variable {jsChain : List PlaneTree → PlaneTree}
variable {jsCollapseEven jsCollapseOdd : PlaneTree → PlaneTree}
variable (appendLastChild_eq : ∀ s c, appendLastChild s c = PlaneTree.node (s.children ++ [c]))
variable (jsChain_nil : jsChain [] = PlaneTree.leaf)
variable (jsChain_cons : ∀ s ss, jsChain (s :: ss) = appendLastChild s (jsChain ss))
variable (jsCollapseEven_node : ∀ ts,
  jsCollapseEven (PlaneTree.node ts) = jsChain (ts.map jsCollapseOdd))
variable (jsCollapseOdd_node : ∀ ts,
  jsCollapseOdd (PlaneTree.node ts) = PlaneTree.node (ts.map jsCollapseEven))

include appendLastChild_eq in
theorem fringe?_jsChain_last (s c : PlaneTree) (u : List ℕ) :
    (appendLastChild s c).fringe? (s.rootDegree :: u) = c.fringe? u := by
  simp [appendLastChild_eq, PlaneTree.rootDegree]

include appendLastChild_eq jsChain_cons in
theorem isVertex_jsChain_cons {s : PlaneTree} {ss : List PlaneTree}
    {u : List ℕ} (h : (jsChain (s :: ss)).IsVertex u) :
    u = [] ∨ ∃ i v, u = i :: v ∧
      ((i < s.rootDegree ∧ s.IsVertex (i :: v)) ∨
        (i = s.rootDegree ∧ (jsChain ss).IsVertex v)) := by
  cases u with
  | nil => exact Or.inl rfl
  | cons i u =>
    obtain ⟨r, hr⟩ := h
    by_cases hi : i < s.rootDegree
    · refine Or.inr ⟨i, u, rfl, Or.inl ⟨hi, r, ?_⟩⟩
      rw [jsChain_cons, appendLastChild_eq, PlaneTree.fringe?_node_cons,
        List.getElem?_append_left (by simpa [PlaneTree.rootDegree] using hi)] at hr
      exact hr
    · by_cases heq : i = s.rootDegree
      · refine Or.inr ⟨i, u, rfl, Or.inr ⟨heq, r, ?_⟩⟩
        rw [jsChain_cons, heq, fringe?_jsChain_last appendLastChild_eq] at hr
        exact hr
      · have hlen : (s.children ++ [jsChain ss]).length ≤ i := by
          simp only [List.length_append, List.length_singleton]
          have hi' : s.rootDegree < i := by omega
          change s.rootDegree + 1 ≤ i
          omega
        simp [jsChain_cons, appendLastChild_eq, List.getElem?_eq_none_iff.mpr hlen] at hr

def jsInvEvenProp (jsCollapseEven : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ u : List ℕ, (jsCollapseEven t).IsVertex u →
    t.IsVertex (jsEvenInv t u) ∧ jsEvenAddress t (jsEvenInv t u) = u

def jsInvOddProp (jsCollapseOdd : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ u : List ℕ, (jsCollapseOdd t).IsVertex u →
    t.IsVertex (jsOddInv t u) ∧ jsOddAddress t (jsOddInv t u) = u

include jsCollapseOdd_node in
theorem rootDegree_jsCollapseOdd (t : PlaneTree) :
    (jsCollapseOdd t).rootDegree = t.rootDegree := by
  cases t with
  | node ts => simp [jsCollapseOdd_node, PlaneTree.rootDegree]


include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
theorem jsInv_pair (t : PlaneTree) :
    jsInvEvenProp jsCollapseEven t ∧ jsInvOddProp jsCollapseOdd t := by
  induction t with
  | node ts ih =>
    have evenNode : ∀ ts : List PlaneTree,
        (∀ s ∈ ts, jsInvEvenProp jsCollapseEven s ∧ jsInvOddProp jsCollapseOdd s) →
          jsInvEvenProp jsCollapseEven (PlaneTree.node ts) := by
      intro rs hrs
      induction rs with
      | nil =>
        intro u hu
        have hu0 : u = [] := by
          cases u with
          | nil => rfl
          | cons i u =>
            simp [jsCollapseEven_node, jsChain_nil, PlaneTree.IsVertex, PlaneTree.leaf] at hu
        subst u
        exact ⟨(by exact ⟨_, rfl⟩), jsEvenAddress_node_nil []⟩
      | cons s ss ihss =>
        intro u hu
        rw [jsCollapseEven_node, List.map_cons] at hu
        rcases isVertex_jsChain_cons appendLastChild_eq jsChain_cons hu with rfl |
          ⟨i, u, rfl, h | h⟩
        · have hinv : jsEvenInv (PlaneTree.node (s :: ss)) [] = [0] := by
            simp [jsEvenInv, jsInvData, jsEvenInvChain]
          refine ⟨?_, ?_⟩
          · rw [hinv]
            exact ⟨s, by rw [PlaneTree.fringe?_node_cons]; rfl⟩
          · rw [hinv, jsEvenAddress_node_cons]
            simp [jsOddAddress_nil]
        · have hi : i < s.rootDegree := by
            rw [← rootDegree_jsCollapseOdd jsCollapseOdd_node]
            exact h.1
          have hs := (hrs s (by simp)).2 (i :: u) h.2
          have hinv : jsEvenInv (PlaneTree.node (s :: ss)) (i :: u) =
              0 :: jsOddInv s (i :: u) := by
            simp only [jsEvenInv, jsInvData, PlaneTree.fold_node, List.map_cons,
              jsEvenInvChain]
            split_ifs with hlt
            · rfl
            · exact (hlt ((rootDegree_jsInvData s) ▸ hi)).elim
            · exact (hlt ((rootDegree_jsInvData s) ▸ hi)).elim
          rw [hinv]
          refine ⟨?_, ?_⟩
          · obtain ⟨r, hr⟩ := hs.1
            refine ⟨r, ?_⟩
            simpa only [PlaneTree.fringe?_node_cons, List.getElem?_cons_zero,
              Option.bind_some] using hr
          · rw [jsEvenAddress_node_cons]
            simpa only [List.take_zero, List.map_nil, List.nil_append,
              List.getElem?_cons_zero] using hs.2
        · have htail : jsInvEvenProp jsCollapseEven (PlaneTree.node ss) := ihss (fun r hr =>
            hrs r (by simp [hr]))
          have hu' : (jsCollapseEven (PlaneTree.node ss)).IsVertex u := by
            rw [jsCollapseEven_node]
            exact h.2
          have hs := htail u hu'
          have heq : i = (jsInvData s).1 := by
            calc
              i = (jsCollapseOdd s).rootDegree := h.1
              _ = s.rootDegree := rootDegree_jsCollapseOdd jsCollapseOdd_node s
              _ = (jsInvData s).1 := (rootDegree_jsInvData s).symm
          have hi : i = s.rootDegree := by
            rw [← rootDegree_jsInvData]
            exact heq
          have hinv : jsEvenInv (PlaneTree.node (s :: ss)) (i :: u) =
              jsInvLift (jsEvenInv (PlaneTree.node ss) u) := by
            simp only [jsEvenInv, jsInvData, PlaneTree.fold_node, List.map_cons,
              jsEvenInvChain]
            split_ifs with hlt heq'
            · have hlt' : i < s.rootDegree := by
                rw [← rootDegree_jsInvData]
                exact hlt
              omega
            · cases ss with
              | nil => simp [jsEvenInvChain, jsInvLift]
              | cons r rs => simp [jsInvLift]
            · exact (heq' heq).elim
          rw [hinv]
          cases w : jsEvenInv (PlaneTree.node ss) u with
          | nil =>
            rw [w] at hs
            rw [jsInvLift, jsEvenAddress_node_nil]
            refine ⟨(by exact ⟨_, rfl⟩), ?_⟩
            rw [← hs.2, jsEvenAddress_node_nil, List.map_cons, hi]
          | cons j v =>
            rw [w] at hs
            rw [jsInvLift]
            obtain ⟨r, hr⟩ := hs.1
            refine ⟨?_, ?_⟩
            · refine ⟨r, ?_⟩
              simpa only [PlaneTree.fringe?_node_cons, List.getElem?_cons_succ] using hr
            · rw [jsEvenAddress_node_cons]
              rw [jsEvenAddress_node_cons] at hs
              rw [← hs.2, hi]
              simp only [List.take_succ_cons, List.map_cons, List.getElem?_cons_succ,
                List.cons_append]
    constructor
    · exact evenNode ts ih
    · intro u hu
      cases u with
      | nil =>
        have hinv : jsOddInv (PlaneTree.node ts) [] = [] := by
          simp [jsOddInv, jsInvData]
        rw [hinv]
        exact ⟨(by exact ⟨_, rfl⟩), jsOddAddress_node_nil ts⟩
      | cons i u =>
        obtain ⟨r, hr⟩ := hu
        rw [jsCollapseOdd_node, PlaneTree.fringe?_node_cons, List.getElem?_map] at hr
        cases hsi : ts[i]? with
        | none => simp [hsi] at hr
        | some s =>
          simp only [hsi, Option.map_some, Option.bind_some] at hr
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
          have hmem : s ∈ ts := by
            rw [← hget]
            exact List.getElem_mem hi
          have hs := (ih s hmem).1 u ⟨r, hr⟩
          have hinv : jsOddInv (PlaneTree.node ts) (i :: u) =
              i :: jsEvenInv s u := by
            simp only [jsOddInv, jsInvData, PlaneTree.fold_node]
            simp only [List.getElem?_map, hsi, Option.map_some]
            change i :: jsEvenInv s u = _
            rfl
          rw [hinv]
          refine ⟨?_, ?_⟩
          · obtain ⟨q, hq⟩ := hs.1
            refine ⟨q, ?_⟩
            simpa only [PlaneTree.fringe?_node_cons, hsi, Option.bind_some] using hq
          · rw [jsOddAddress_node_cons, hsi]
            exact congrArg (i :: ·) hs.2

include appendLastChild_eq jsChain_nil jsChain_cons in
theorem fringe?_jsChain_rootDegrees (ts : List PlaneTree) :
    (jsChain ts).fringe? (ts.map PlaneTree.rootDegree) = some PlaneTree.leaf := by
  induction ts with
  | nil => rw [List.map_nil, jsChain_nil, PlaneTree.fringe?_nil]
  | cons s ts ih =>
    rw [List.map_cons, jsChain_cons, fringe?_jsChain_last appendLastChild_eq]
    exact ih

include appendLastChild_eq jsChain_cons in
theorem fringe?_jsChain_take (ts : List PlaneTree) :
    ∀ i : ℕ, ∀ hi : i < ts.length,
      (jsChain ts).fringe? ((ts.take i).map PlaneTree.rootDegree) =
        some (appendLastChild ts[i] (jsChain (ts.drop (i + 1)))) := by
  intro i
  induction i generalizing ts with
  | zero =>
    intro hi
    cases ts with
    | nil => simp at hi
    | cons s ts => simp [jsChain_cons]
  | succ i ih =>
    intro hi
    cases ts with
    | nil => simp at hi
    | cons s ts =>
      simp only [List.take_succ_cons, List.map_cons, jsChain_cons,
        fringe?_jsChain_last appendLastChild_eq]
      exact ih ts (by simpa using hi)

def jsLeafEvenProp (jsCollapseEven : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ u : List ℕ, t.IsVertex u →
    ((jsCollapseEven t).IsLeaf (jsEvenAddress t u) ↔ Even u.length)

def jsLeafOddProp (appendLastChild : PlaneTree → PlaneTree → PlaneTree)
    (jsCollapseOdd : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ (c : PlaneTree) (u : List ℕ), t.IsVertex u →
    ((appendLastChild (jsCollapseOdd t) c).IsLeaf (jsOddAddress t u) ↔ Odd u.length)

include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
theorem jsLeaf_pair (t : PlaneTree) :
    jsLeafEvenProp jsCollapseEven t ∧ jsLeafOddProp appendLastChild jsCollapseOdd t := by
  induction t with
  | node ts ih =>
    constructor
    · intro u hu
      cases u with
      | nil =>
        rw [jsCollapseEven_node, jsEvenAddress_node_nil]
        have hmap : (ts.map jsCollapseOdd).map PlaneTree.rootDegree =
            ts.map PlaneTree.rootDegree := by
          simp [List.map_map, Function.comp_def, rootDegree_jsCollapseOdd jsCollapseOdd_node]
        change (jsChain (ts.map jsCollapseOdd)).fringe? _ = some PlaneTree.leaf ↔ _
        rw [← hmap, fringe?_jsChain_rootDegrees appendLastChild_eq jsChain_nil jsChain_cons]
        simp
      | cons i u =>
        obtain ⟨r, hr⟩ := hu
        rw [PlaneTree.fringe?_node_cons] at hr
        cases hsi : ts[i]? with
        | none => simp [hsi] at hr
        | some s =>
          simp only [hsi, Option.bind_some] at hr
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
          have hmem : s ∈ ts := by
            rw [← hget]
            exact List.getElem_mem hi
          rw [jsCollapseEven_node, jsEvenAddress_node_cons, hsi]
          have hmap : ((ts.map jsCollapseOdd).take i).map PlaneTree.rootDegree =
              (ts.take i).map PlaneTree.rootDegree := by
            simp only [List.map_take, List.map_map, Function.comp_def]
            apply congrArg (List.take i)
            apply List.map_congr_left
            intro a ha
            exact rootDegree_jsCollapseOdd jsCollapseOdd_node a
          change (jsChain (ts.map jsCollapseOdd)).fringe? (_ ++ _) = _ ↔ _
          rw [PlaneTree.fringe?_append, ← hmap,
            fringe?_jsChain_take appendLastChild_eq jsChain_cons _ _ (by simpa using hi)]
          have hc : (ts.map jsCollapseOdd)[i]'(by simpa using hi) = jsCollapseOdd s := by
            rw [List.getElem_map, hget]
          simp only [hc, Option.bind_some]
          simpa only [PlaneTree.IsLeaf, List.length_cons, Nat.even_add_one,
            Nat.not_even_iff_odd] using (ih s hmem).2 _ u ⟨r, hr⟩
    · intro c u hu
      cases u with
      | nil =>
        rw [jsOddAddress_nil]
        simp [PlaneTree.IsLeaf, appendLastChild_eq, PlaneTree.leaf,
          PlaneTree.node_inj]
      | cons i u =>
        obtain ⟨r, hr⟩ := hu
        rw [PlaneTree.fringe?_node_cons] at hr
        cases hsi : ts[i]? with
        | none => simp [hsi] at hr
        | some s =>
          simp only [hsi, Option.bind_some] at hr
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
          have hmem : s ∈ ts := by
            rw [← hget]
            exact List.getElem_mem hi
          rw [jsOddAddress_node_cons, hsi, jsCollapseOdd_node]
          change (appendLastChild (PlaneTree.node _) c).fringe? _ = _ ↔ _
          rw [appendLastChild_eq, PlaneTree.fringe?_node_cons,
            PlaneTree.children_node, List.getElem?_append_left (by simpa using hi),
            List.getElem?_map, hsi]
          simp only [Option.map_some, Option.bind_some]
          simpa only [PlaneTree.IsLeaf, List.length_cons, Nat.odd_add_one,
            Nat.not_odd_iff_even] using (ih s hmem).1 u ⟨r, hr⟩

include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
/-- A transported source address is a JS leaf exactly when its source depth is even. -/
theorem isLeaf_jsEvenAddress_iff (t : PlaneTree) (v : {u : List ℕ // t.IsVertex u}) :
    (jsCollapseEven t).IsLeaf (jsEvenAddress t v.1) ↔ Even v.1.length := by
  exact (jsLeaf_pair appendLastChild_eq jsChain_nil jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t).1 v.1 v.property

include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
/-- Every valid JS address has a valid source preimage under the explicit even address map. -/
theorem exists_vertex_jsEvenAddress (t : PlaneTree)
    (w : {u : List ℕ // (jsCollapseEven t).IsVertex u}) :
    ∃ v : {u : List ℕ // t.IsVertex u}, jsEvenAddress t v.1 = w.1 := by
  have h := (jsInv_pair appendLastChild_eq jsChain_nil jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t).1 w.1 w.property
  exact ⟨⟨jsEvenInv t w.1, h.1⟩, h.2⟩

include appendLastChild_eq in
theorem isVertex_appendLastChild_left (s c : PlaneTree) {u : List ℕ}
    (h : s.IsVertex u) : (appendLastChild s c).IsVertex u := by
  cases u with
  | nil => exact PlaneTree.isVertex_nil _
  | cons i u =>
    obtain ⟨r, hr⟩ := h
    rw [PlaneTree.fringe?_cons] at hr
    cases hi : s.children[i]? with
    | none => simp [hi] at hr
    | some si =>
      have hil : i < s.children.length := by
        by_contra hn
        have hn' : s.children.length ≤ i := by omega
        rw [List.getElem?_eq_none_iff.mpr hn'] at hi
        simp at hi
      simp only [hi, Option.bind_some] at hr
      refine ⟨r, ?_⟩
      simpa only [appendLastChild_eq, PlaneTree.fringe?_node_cons,
        List.getElem?_append_left hil, hi, Option.bind_some] using hr


include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
theorem isVertex_jsAddress_pair (t : PlaneTree) :
    (∀ v : t.Vertex, (jsCollapseEven t).IsVertex (jsEvenAddress t v.1)) ∧
      ∀ u : List ℕ, t.IsVertex u → (jsCollapseOdd t).IsVertex (jsOddAddress t u) := by
  induction t with
  | node ts ih =>
    constructor
    · rintro ⟨u, hu⟩
      cases u with
      | nil =>
        refine ⟨PlaneTree.leaf, ?_⟩
        rw [jsEvenAddress_node_nil, jsCollapseEven_node]
        have hmap : (ts.map jsCollapseOdd).map PlaneTree.rootDegree =
            ts.map PlaneTree.rootDegree := by
          simp [List.map_map, Function.comp_def, rootDegree_jsCollapseOdd jsCollapseOdd_node]
        rw [← hmap]
        exact fringe?_jsChain_rootDegrees appendLastChild_eq jsChain_nil jsChain_cons _
      | cons i u =>
        have hu' : (PlaneTree.node ts).IsVertex ([i] ++ u) := by simpa using hu
        obtain ⟨s, hs, hsu⟩ := (PlaneTree.isVertex_append_iff _ _ _).mp hu'
        have hsi : ts[i]? = some s := by
          simpa [PlaneTree.fringe?_node_cons] using hs
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
        have hvalid : s.IsVertex u := hsu
        have hmem : s ∈ ts := by
          rw [← hget]
          exact List.getElem_mem hi
        rw [jsEvenAddress_node_cons, hsi, jsCollapseEven_node]
        apply (PlaneTree.isVertex_append_iff _ _ _).mpr
        have hmap : ((ts.map jsCollapseOdd).take i).map PlaneTree.rootDegree =
            (ts.take i).map PlaneTree.rootDegree := by
          simp only [List.map_take]
          apply congrArg (List.take i)
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro r hr
          exact rootDegree_jsCollapseOdd jsCollapseOdd_node r
        refine ⟨appendLastChild (jsCollapseOdd s)
          (jsChain ((ts.map jsCollapseOdd).drop (i + 1))), ?_, ?_⟩
        · rw [← hmap]
          have hc : (ts.map jsCollapseOdd)[i]'(by simpa using hi) = jsCollapseOdd s := by
            rw [List.getElem_map, hget]
          simpa only [hc] using
            fringe?_jsChain_take appendLastChild_eq jsChain_cons (ts.map jsCollapseOdd) i
              (by simpa using hi)
        · apply isVertex_appendLastChild_left appendLastChild_eq
          exact (ih s hmem).2 u hvalid
    · intro u hu
      cases u with
      | nil => exact PlaneTree.isVertex_nil _
      | cons i u =>
        have hu' : (PlaneTree.node ts).IsVertex ([i] ++ u) := by simpa using hu
        obtain ⟨s, hs, hsu⟩ := (PlaneTree.isVertex_append_iff _ _ _).mp hu'
        have hsi : ts[i]? = some s := by
          simpa [PlaneTree.fringe?_node_cons] using hs
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
        have hmem : s ∈ ts := by
          rw [← hget]
          exact List.getElem_mem hi
        obtain ⟨r, hr⟩ := (ih s hmem).1 ⟨u, hsu⟩
        refine ⟨r, ?_⟩
        rw [jsCollapseOdd_node]
        rw [jsOddAddress_node_cons, hsi]
        simp only [PlaneTree.fringe?_node_cons, List.getElem?_map, hsi, Option.map_some,
          Option.bind_some]
        exact hr


end Collapse

theorem jsAppend_eq (s c : PlaneTree) :
    appendLastChild s c = PlaneTree.node (s.children ++ [c]) := rfl

theorem jsChain_empty : jsChain [] = PlaneTree.leaf := rfl

theorem jsChain_step (s : PlaneTree) (ss : List PlaneTree) :
    jsChain (s :: ss) = appendLastChild s (jsChain ss) := rfl

-- The address component follows the recursion of the JS collapse.
def jsVertexAddress (t : PlaneTree) (u : t.Vertex) : List ℕ :=
  let data : PlaneTree → ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ)) :=
    PlaneTree.fold fun children =>
      (children.length,
        (fun a => match a with
          | [] => children.map Prod.fst
          | i :: tail => (children.take i).map Prod.fst ++
              ((children[i]?).map (fun child => child.2.2 tail)).getD [],
        fun a => match a with
          | [] => []
          | i :: tail => ((children[i]?).map (fun child => i :: child.2.1 tail)).getD []))
  (data t).2.1 u.1

theorem isVertex_jsVertexAddress (t : PlaneTree) (u : t.Vertex) :
    (jsCollapseEven t).IsVertex (jsVertexAddress t u) := by
  exact (isVertex_jsAddress_pair jsAppend_eq jsChain_empty jsChain_step
    jsCollapseEven_node jsCollapseOdd_node t).1 u

def jsVertexMap (t : PlaneTree) (u : t.Vertex) : (jsCollapseEven t).Vertex :=
  ⟨jsVertexAddress t u, isVertex_jsVertexAddress t u⟩

theorem jsVertexMap_bijective (t : PlaneTree) :
    Function.Bijective (jsVertexMap t) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro w
    obtain ⟨u, hu⟩ := exists_vertex_jsEvenAddress jsAppend_eq jsChain_empty
      jsChain_step jsCollapseEven_node jsCollapseOdd_node t w
    exact ⟨u, Subtype.ext hu⟩
  · simp only [BGW.ContinuumTrees.FiniteTree.card_vertex, size_jsCollapseEven]

theorem isLeaf_jsVertexMap_iff (t : PlaneTree) (u : t.Vertex) :
    Even u.1.length ↔ (jsCollapseEven t).IsLeaf (jsVertexMap t u).1 := by
  exact (isLeaf_jsEvenAddress_iff jsAppend_eq jsChain_empty jsChain_step
    jsCollapseEven_node jsCollapseOdd_node t u).symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxWhite.
/-!
# The white contour and the collapse DFS

At a white vertex the JS collapse replaces the sequence of black children by a last-child
chain. The contour at white visits projects to the rightmost leaf along this chain.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsCollapseEven jsCollapseOdd jsCollapseEven_node jsCollapseOdd_node
  jsChain appendLastChild)
namespace GrowthFragmentationMartingales.P61.Mobile

/-- Address of the rightmost leaf, used to identify a DFS position with a white corner. -/
def rightmostLeafAddress : PlaneTree → List ℕ :=
  PlaneTree.fold fun cs => match cs.reverse with
    | [] => []
    | c :: _ => (cs.length - 1) :: c

theorem rightmostLeafAddress_node (ts : List PlaneTree) (s : PlaneTree) :
    rightmostLeafAddress (node (ts ++ [s])) =
      ts.length :: rightmostLeafAddress s := by
  simp [rightmostLeafAddress, PlaneTree.fold_node, List.reverse_append]

theorem fringe_rightmostLeafAddress (t : PlaneTree) :
    t.fringe? (rightmostLeafAddress t) = some leaf := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts s =>
      rw [rightmostLeafAddress_node, fringe?_node_cons]
      simpa using ih s (by simp)

theorem vertexContour_parity (t : PlaneTree) (i : ℕ) (hi : i < t.vertexContour.length) :
    t.vertexContour[i].length % 2 = i % 2 := by
  induction i with
  | zero =>
    have h := head?_vertexContour t
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at h
    simp [h]
  | succ i ih =>
    have hi' : i < t.vertexContour.length := by omega
    have hprev := ih hi'
    have hadj := List.isChain_iff_getElem.mp (isChain_vertexContour t) i hi
    have hdist := graphDist_add_two_lca t.vertexContour[i] t.vertexContour[i + 1]
    omega

def whiteAddresses (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.filter (fun a => a.length % 2 == 0)

def blackAddresses (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.filter (fun a => a.length % 2 == 1)

def projectedAddress (t : PlaneTree) (a : List ℕ) : List ℕ :=
  a ++ ((t.fringe? a).map rightmostLeafAddress).getD []

def projectedDFS (t : PlaneTree) : List (List ℕ) :=
  t.vertices.map (projectedAddress t)

theorem whiteAddresses_node (ts : List PlaneTree) :
    whiteAddresses (node ts) =
      [] :: (ts.mapIdx (fun i s => (blackAddresses s).map (i :: ·) ++ [[]])).flatten := by
  rw [whiteAddresses, vertexContour_node, List.filter_cons]
  simp only [List.length_nil, Nat.zero_mod, beq_self_eq_true, ↓reduceIte,
    List.filter_flatten]
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_mapIdx, List.filter_append, List.filter_map]
  congr 2
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, List.length_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem blackAddresses_node (ts : List PlaneTree) :
    blackAddresses (node ts) =
      (ts.mapIdx (fun i s => (whiteAddresses s).map (i :: ·))).flatten := by
  rw [blackAddresses, vertexContour_node, List.filter_cons]
  simp only [List.length_nil, Nat.zero_mod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    List.filter_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_mapIdx, List.filter_append, List.filter_map]
  simp only [List.filter_cons, List.length_nil, Nat.zero_mod, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, whiteAddresses]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, List.length_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem projectedDFS_node (ts : List PlaneTree) :
    projectedDFS (node ts) =
      rightmostLeafAddress (node ts) ::
        (ts.mapIdx (fun i s => (projectedDFS s).map (i :: ·))).flatten := by
  rw [projectedDFS, vertices_node, List.map_cons, List.map_flatten]
  change rightmostLeafAddress (node ts) :: _ = _
  congr 1
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hit : i < ts.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_mapIdx, projectedDFS, List.map_map]
  apply List.map_congr_left
  intro a _
  simp [projectedAddress, List.getElem?_eq_getElem hit]

def shiftFirst : List ℕ → List ℕ
  | [] => []
  | i :: a => (i + 1) :: a

theorem whiteAddresses_cons (s : PlaneTree) (ss : List PlaneTree) :
    whiteAddresses (node (s :: ss)) =
      ([] :: (blackAddresses s).map (0 :: ·)) ++
        (whiteAddresses (node ss)).map shiftFirst := by
  rw [whiteAddresses_node, whiteAddresses_node]
  simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons, shiftFirst, List.cons_append,
    List.map_flatten, List.append_assoc, List.nil_append]
  congr 3
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_map, List.getElem_mapIdx, List.map_map, shiftFirst, Function.comp_def]

theorem jsEvenAddress_shiftFirst (s : PlaneTree) (ss : List PlaneTree) (a : List ℕ) :
    jsEvenAddress (node (s :: ss)) (shiftFirst a) =
      s.rootDegree :: jsEvenAddress (node ss) a := by
  cases a with
  | nil => simp [shiftFirst, jsEvenAddress_node_nil]
  | cons i a =>
    rw [shiftFirst, jsEvenAddress_node_cons, jsEvenAddress_node_cons]
    simp

theorem jsOddAddress_blackAddresses (ts : List PlaneTree)
    (ih : ∀ s ∈ ts, (whiteAddresses s).map (jsEvenAddress s) =
      projectedDFS (jsCollapseEven s)) :
    (blackAddresses (node ts)).map (jsOddAddress (node ts)) =
      (ts.mapIdx (fun i s => (projectedDFS (jsCollapseEven s)).map (i :: ·))).flatten := by
  rw [blackAddresses_node, List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hit : i < ts.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_mapIdx]
  rw [← ih ts[i] (List.getElem_mem hit), List.map_map, List.map_map]
  apply List.map_congr_left
  intro a _
  rw [Function.comp_apply, Function.comp_apply, jsOddAddress_node_cons,
    List.getElem?_eq_getElem hit]

theorem jsEvenAddress_whiteAddresses_pair (t : PlaneTree) :
    (whiteAddresses t).map (jsEvenAddress t) = projectedDFS (jsCollapseEven t) ∧
      (blackAddresses t).map (jsOddAddress t) =
        (t.children.mapIdx (fun i u =>
          (projectedDFS (jsCollapseEven u)).map (i :: ·))).flatten := by
  induction t with
  | node ts ih =>
    have h : ∀ ts : List PlaneTree,
        (∀ s ∈ ts, (blackAddresses s).map (jsOddAddress s) =
          (s.children.mapIdx (fun i u =>
            (projectedDFS (jsCollapseEven u)).map (i :: ·))).flatten) →
        (whiteAddresses (node ts)).map (jsEvenAddress (node ts)) =
          projectedDFS (jsCollapseEven (node ts)) := by
      intro ts hs
      induction ts with
      | nil => rfl
      | cons s ss ihss =>
        let tail := jsCollapseEven (node ss)
        have htree : jsCollapseEven (node (s :: ss)) =
            node (s.children.map jsCollapseEven ++ [tail]) := by
          rw [jsCollapseEven_node, List.map_cons, jsChain_step, jsAppend_eq]
          cases s with
          | node rs => simp only [jsCollapseOdd_node, children_node, tail, jsCollapseEven_node]
        have hright (l : List PlaneTree) :
            rightmostLeafAddress (jsCollapseEven (node l)) = l.map PlaneTree.rootDegree := by
          rw [jsCollapseEven_node]
          induction l with
          | nil => rfl
          | cons u us ihu =>
            rw [List.map_cons, jsChain_step, jsAppend_eq, rightmostLeafAddress_node]
            have hd : (jsCollapseOdd u).children.length = u.rootDegree :=
              rootDegree_jsCollapseOdd jsCollapseOdd_node u
            rw [hd, ihu, List.map_cons]
        have heven : (whiteAddresses (node ss)).map (jsEvenAddress (node ss)) =
            projectedDFS tail := ihss (fun u hu => hs u (List.mem_cons_of_mem _ hu))
        have hfirst (a : List ℕ) :
            jsEvenAddress (node (s :: ss)) (0 :: a) = jsOddAddress s a := by
          simp [jsEvenAddress_node_cons]
        rw [whiteAddresses_cons, List.map_append, List.map_cons, jsEvenAddress_node_nil,
          List.map_map, List.map_map, htree, projectedDFS_node, List.mapIdx_concat,
          List.flatten_append, List.flatten_singleton, ← List.cons_append]
        simp only [List.length_map, ← htree, hright]
        congr 1
        congr 1
        · have hmap :
              (blackAddresses s).map (jsEvenAddress (node (s :: ss)) ∘ (0 :: ·)) =
                (blackAddresses s).map (jsOddAddress s) :=
              List.map_congr_left (fun a _ => hfirst a)
          rw [hmap, hs s List.mem_cons_self]
          apply congrArg List.flatten
          apply List.ext_getElem (by simp)
          intro i hi hj
          simp only [List.getElem_map, List.getElem_mapIdx]
        · rw [← heven, List.map_map]
          apply List.map_congr_left
          intro a _
          simp [jsEvenAddress_shiftFirst, PlaneTree.rootDegree]
    constructor
    · exact h ts (fun s hs => (ih s hs).2)
    · simpa only [children_node] using
        jsOddAddress_blackAddresses ts (fun s hs => (ih s hs).1)

theorem jsEvenAddress_whiteAddresses (t : PlaneTree) :
    (whiteAddresses t).map (jsEvenAddress t) = projectedDFS (jsCollapseEven t) :=
  (jsEvenAddress_whiteAddresses_pair t).1

theorem getElem?_filter_alternate {α : Type*} (p : α → Bool)
    (l : List α) (hp : ∀ i (hi : i < l.length), p l[i] = (i % 2 == 0)) (j : ℕ) :
    (l.filter p)[j]? = l[2 * j]? := by
  cases l with
  | nil => simp
  | cons a l =>
    have ha : p a = true := hp 0 (by simp)
    cases l with
    | nil =>
      simp only [List.filter_cons, ha, List.filter_nil, ↓reduceIte]
      cases j <;> simp
    | cons b l =>
      have hb : p b = false := hp 1 (by simp)
      have hl (i : ℕ) (hi : i < l.length) : p l[i] = (i % 2 == 0) := by
        have hp' := hp (i + 2) (by simp only [List.length_cons]; omega)
        have hmod : (i + 2) % 2 = i % 2 := by omega
        simpa only [List.getElem_cons_succ, hmod] using hp'
      cases j with
      | zero => simp [ha]
      | succ j =>
        rw [show 2 * (j + 1) = 2 * j + 2 by omega]
        simpa only [List.filter_cons, ha, hb, ↓reduceIte, Bool.false_eq_true,
          List.getElem?_cons_succ] using getElem?_filter_alternate p l hl j
termination_by l.length

theorem getElem?_whiteAddresses (t : PlaneTree) (j : ℕ) :
    (whiteAddresses t)[j]? = t.vertexContour[2 * j]? :=
  getElem?_filter_alternate _ _ (fun i hi => by rw [vertexContour_parity t i hi]) j

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContour.
/-!
# Labelled mobiles: expanded white contour and corner insertion

Janson–Stefánsson vertex addresses, the white-contour label successor, and the explicit dart
rotation used by the forward BDG/JS construction.
-/

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal
namespace GrowthFragmentationMartingales.P61.Mobile
open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsCollapseEven_jsExpandEven
  jsExpandEven_jsCollapseEven size_jsCollapseEven size_jsExpandEven)

theorem vertex_length_lt_size {t : PlaneTree} {a : List ℕ}
    (ha : t.IsVertex a) : a.length < t.size := by
  induction t generalizing a with
  | node cs ih =>
    cases a with
    | nil => simp
    | cons i a =>
      obtain ⟨s, hs, ha⟩ := (isVertex_append_iff (node cs) [i] a).mp (by simpa using ha)
      have hs' : cs[i]? = some s := by simpa [PlaneTree.fringe?] using hs
      have hmem : s ∈ cs := List.mem_of_getElem? hs'
      have hlt := ih s hmem ha
      have hsle : s.size ≤ (cs.map PlaneTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [PlaneTree.size_node]
      simp only [List.length_cons]
      omega

theorem outdegree_lt_subtree_size {t : PlaneTree} (u : t.Vertex) :
    outdegree u < (subtree u).size := by
  cases hs : subtree u with
  | node cs =>
    simp only [outdegree, hs, PlaneTree.rootDegree_node, PlaneTree.size_node]
    have hlen : (cs.map PlaneTree.size).length ≤ (cs.map PlaneTree.size).sum :=
      List.length_le_sum_of_one_le _ (by
        intro d hd
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
        exact PlaneTree.size_pos r)
    simp only [List.length_map] at hlen
    omega

theorem subtree_size_le {t : PlaneTree} (u : t.Vertex) : (subtree u).size ≤ t.size := by
  have hlookup := t.getElem?_vertices_dfsEquiv (t.dfsEquiv.symm u)
  rw [Equiv.apply_symm_apply] at hlookup
  have h := fringe_end_le_size hlookup (fringe_subtree u)
  omega

theorem labelBridge_bounded_below {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    -(i.1 : ℤ) ≤ b.value i := by
  induction i using Fin.induction with
  | zero => simp [b.start]
  | succ i ih =>
    have h := b.step i
    simp only [Fin.val_succ, Fin.val_castSucc] at *
    omega

theorem labelBridge_bounded_above {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i ≤ (k : ℤ) - i.1 := by
  induction i using Fin.reverseInduction with
  | last => simp [b.finish]
  | cast i ih =>
    have h := b.step i
    simp only [Fin.val_succ, Fin.val_castSucc] at *
    omega

theorem label_abs_le_address (L : WellLabelledPlaneTree) (a : List ℕ)
    (ha : L.tree.IsVertex a) : |L.label ⟨a, ha⟩| ≤ (a.length * L.tree.size : ℕ) := by
  induction a using List.reverseRecOn with
  | nil => simp [L.label_root]
  | append_singleton a i ih =>
    have hua : L.tree.IsVertex a := ha.prefix
    let u : L.tree.Vertex := ⟨a, hua⟩
    have hi : i < outdegree u := (isVertex_append_singleton_iff (fringe_subtree u) i).mp ha
    let j : Fin (outdegree u) := ⟨i, hi⟩
    let v : InternalVertex L.tree := ⟨u, by omega⟩
    have hv : (labelBridgeAt L v).value j.succ =
        L.label (childVertex u j) - L.label u := (labelBridgeAt_value L v).2 j
    have hl : -(j.succ.1 : ℤ) ≤ (labelBridgeAt L v).value j.succ :=
      labelBridge_bounded_below (labelBridgeAt L v) j.succ
    have hu : (labelBridgeAt L v).value j.succ ≤ (outdegree u : ℤ) - j.succ.1 :=
      labelBridge_bounded_above (labelBridgeAt L v) j.succ
    have hcv : (⟨a ++ [i], ha⟩ : L.tree.Vertex) = childVertex u j := rfl
    have hrel : L.label ⟨a ++ [i], ha⟩ = L.label u + (labelBridgeAt L v).value j.succ := by
      rw [hcv, hv]
      omega
    rw [hrel]
    have hb : |(labelBridgeAt L v).value j.succ| ≤ (outdegree u : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have hparent := ih hua
    have hout : outdegree u ≤ L.tree.size :=
      (outdegree_lt_subtree_size u).le.trans (subtree_size_le u)
    calc
      |L.label u + (labelBridgeAt L v).value j.succ| ≤
          |L.label u| + |(labelBridgeAt L v).value j.succ| := abs_add_le _ _
      _ ≤ (a.length * L.tree.size : ℕ) + outdegree u := add_le_add hparent hb
      _ ≤ ((a ++ [i]).length * L.tree.size : ℕ) := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_mul,
          add_mul, one_mul]
        omega

theorem label_mobile_abs_le {n K : ℕ} (L : LabelledMobileCell n K)
    (u : L.1.tree.Vertex) : |L.1.label u| ≤ (n * n : ℕ) := by
  have h := label_abs_le_address L.1 u.1 u.2
  have hlen := vertex_length_lt_size u.2
  have hs := L.2.1
  have hlenN : u.1.length ≤ n := hlen.le.trans hs.le
  have hp : u.1.length * L.1.tree.size ≤ n * n := calc
    u.1.length * L.1.tree.size ≤ u.1.length * n := Nat.mul_le_mul_left _ hs.le
    _ ≤ n * n := Nat.mul_le_mul_right n hlenN
  apply h.trans
  exact_mod_cast hp

theorem natCard_leaves (t : PlaneTree) :
    Nat.card (LeafVertex t) = t.degreeCount 0 := by
  classical
  let E : LeafVertex t ≃ {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let degree (a : List ℕ) := ((t.fringe? a).map PlaneTree.rootDegree).getD 0
  have hd : t.degrees = t.vertices.map degree := by
    have h := congrArg (List.map (fun d : Option ℕ => d.getD 0))
      (map_fringe?_vertices_rootDegree t)
    simpa [degree, List.map_map, Function.comp_def] using h.symm
  calc
    Nat.card (LeafVertex t) = (t.vertices.toFinset.filter (fun u => t.IsLeaf u)).card := by
      rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = List.countP (fun u => decide (t.IsLeaf u)) t.vertices :=
      (nodup_vertices t).card_eq_countP
    _ = t.degreeCount 0 := by
      rw [PlaneTree.degreeCount, hd, List.count, List.countP_map]
      apply List.countP_congr
      intro a ha
      obtain ⟨r, hr⟩ := (mem_vertices_iff t a).mp ha
      have hleaf : t.IsLeaf a ↔ degree a = 0 := by
        change t.fringe? a = some leaf ↔ ((t.fringe? a).map PlaneTree.rootDegree).getD 0 = 0
        rw [hr]
        cases r with
        | node ts => simp [PlaneTree.leaf, PlaneTree.node_inj]
      simp [hleaf]

theorem finite_labelledMobileCell_proof (n K : ℕ) :
    Finite (LabelledMobileCell n K) := by
  classical
  let _ : Fintype {t : PlaneTree // t.size = n} := (PlaneTree.finite_size_eq n).fintype
  let encode : LabelledMobileCell n K →
      Σ t : {t : PlaneTree // t.size = n}, t.1.Vertex → Fin (2 * n * n + 1) := fun L =>
    ⟨⟨L.1.tree, L.2.1⟩, fun u =>
      let hb := abs_le.mp (label_mobile_abs_le L u)
      let z := L.1.label u + (n * n : ℕ)
      ⟨z.toNat, by
        have hlo : 0 ≤ z := by dsimp only [z]; nlinarith [hb.1, hb.2]
        have hhi : z ≤ (2 * n * n : ℕ) := by
          dsimp only [z]
          have hb2 := hb.2
          push_cast at hb2 ⊢
          nlinarith
        apply (Int.toNat_lt_of_ne_zero (by omega : 2 * n * n + 1 ≠ 0)).2
        have hstep : ((2 * n * n : ℕ) : ℤ) < ((2 * n * n + 1 : ℕ) : ℤ) := by omega
        exact lt_of_le_of_lt hhi hstep⟩⟩
  apply Finite.of_injective encode
  rintro ⟨⟨t, l, lr, lf, ls, ll⟩, ht⟩ ⟨⟨t', l', lr', lf', ls', ll'⟩, ht'⟩ h
  have htree : t = t' := congrArg (fun x => x.1.1) h
  subst t'
  injection h with hfirst hfun
  have hlabels : l = l' := by
    funext u
    have hu := congrArg Fin.val (congrFun hfun u)
    let T : LabelledMobileCell n K := ⟨WellLabelledPlaneTree.mk t l lr lf ls ll, ht⟩
    let T' : LabelledMobileCell n K := ⟨WellLabelledPlaneTree.mk t l' lr' lf' ls' ll', ht'⟩
    have hb := abs_le.mp (label_mobile_abs_le T u)
    have hb' := abs_le.mp (label_mobile_abs_le T' u)
    dsimp [encode] at hu
    have hz : l u + (n * n : ℕ) = l' u + (n * n : ℕ) := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ l u + (n * n : ℕ) by
          dsimp only [T] at hb
          have hb1 := hb.1
          push_cast at hb1 ⊢
          nlinarith),
        ← Int.toNat_of_nonneg (show 0 ≤ l' u + (n * n : ℕ) by
          dsimp only [T'] at hb'
          have hb1' := hb'.1
          push_cast at hb1' ⊢
          nlinarith)]
      exact_mod_cast hu
    omega
  apply Subtype.ext
  cases hlabels
  rfl

/-- Finiteness on a fixed labelled size-and-leaf cell. -/
noncomputable scoped instance LabelledMobileCell.instFinite (n K : ℕ) :
    Finite (LabelledMobileCell n K) := finite_labelledMobileCell_proof n K

/-- Finite enumeration of a labelled size-and-leaf cell. -/
noncomputable scoped instance LabelledMobileCell.instFintype (n K : ℕ) :
    Fintype (LabelledMobileCell n K) := by
  classical
  let _ := LabelledMobileCell.instFinite n K
  exact Fintype.ofFinite _

open scoped LabelledMobileCell


/-- Adjacency in the simplification of a rotation system. -/
def mapAdj {m : ℕ} (R : BDGJSRotationSystem m)
    (v w : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w

theorem mapAdj_symm {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Symm (mapAdj R) := by
  constructor
  rintro v w ⟨d, rfl, rfl⟩
  exact ⟨R.edge d, rfl, by rw [R.edge_involutive]⟩

theorem mapAdj_irrefl {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Irrefl (mapAdj R) := by
  constructor
  rintro v ⟨d, hv, hvd⟩
  obtain ⟨c, hα, hσ⟩ := R.bipartite
  have hc (i : ℤ) (x : Fin (2 * m)) : c ((R.vertex ^ i) x) = c x := by
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (ih (R.vertex x)).trans (hσ x)
    | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have hi : c (R.vertex.symm x) = c x := by
        rw [← hσ]
        simp
      exact (ih (R.vertex.symm x)).trans hi
  have horb : orbit R.vertex d = orbit R.vertex (R.edge d) :=
    hv.trans hvd.symm
  obtain ⟨i, hi⟩ := Quotient.eq.mp horb
  have hcd := hc i d
  rw [hi] at hcd
  have hflip := hα d
  rw [hcd] at hflip
  cases hd : c d <;> simp [hd] at hflip

/-- The simple graph used only for distances. -/
def mapSimpleGraph {m : ℕ} (R : BDGJSRotationSystem m) : SimpleGraph (OrbitClass R.vertex) where
  Adj := mapAdj R
  symm := mapAdj_symm R
  loopless := mapAdj_irrefl R

theorem mapSimpleGraph_connected {m : ℕ} (R : BDGJSRotationSystem m) :
    (mapSimpleGraph R).Connected := by
  cases m with
  | zero =>
    have hv : IsEmpty (OrbitClass R.vertex) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have hf : IsEmpty (OrbitClass (facePerm R)) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have h := R.genus_zero
    have hvc : Nat.card (OrbitClass R.vertex) = 0 := @Nat.card_of_isEmpty _ hv
    have hfc : Nat.card (OrbitClass (facePerm R)) = 0 := @Nat.card_of_isEmpty _ hf
    change Nat.card (OrbitClass R.vertex) + Nat.card (OrbitClass (facePerm R)) = 2 at h
    rw [hvc, hfc] at h
    omega
  | succ m =>
    let root : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    refine { nonempty := ⟨orbit R.vertex root⟩, preconnected := ?_ }
    intro v w
    induction v using Quotient.inductionOn with
    | _ d =>
      induction w using Quotient.inductionOn with
      | _ e =>
        obtain ⟨gs, hgs, hd⟩ := R.connected d e
        have hstep (g : Equiv.Perm (Fin (2 * (m + 1)))) (hg : g ∈ gs)
            (x : Fin (2 * (m + 1))) :
            (mapSimpleGraph R).Reachable (orbit R.vertex x)
              (orbit R.vertex (g x)) := by
          rcases hgs g hg with rfl | rfl | rfl | rfl
          · exact (show (mapSimpleGraph R).Adj _ _ from ⟨x, rfl, rfl⟩).reachable
          · have ha : (mapSimpleGraph R).Adj (orbit R.vertex (R.edge.symm x))
                (orbit R.vertex x) :=
              ⟨R.edge.symm x, rfl, by rw [R.edge.apply_symm_apply]⟩
            exact ha.reachable.symm
          · have he : orbit R.vertex (R.vertex x) = orbit R.vertex x :=
              Quotient.sound (show R.vertex.SameCycle (R.vertex x) x from ⟨-1, by
              change R.vertex.symm (R.vertex x) = x
              exact R.vertex.symm_apply_apply x⟩)
            rw [he]
          · have he : orbit R.vertex (R.vertex.symm x) = orbit R.vertex x :=
              Quotient.sound (show R.vertex.SameCycle (R.vertex.symm x) x from ⟨1, by
              change R.vertex (R.vertex.symm x) = x
              exact R.vertex.apply_symm_apply x⟩)
            rw [he]
        have hreach : ∀ (l : List (Equiv.Perm (Fin (2 * (m + 1))))), l ⊆ gs →
            ∀ x : Fin (2 * (m + 1)), (mapSimpleGraph R).Reachable
              (orbit R.vertex x)
              (orbit R.vertex (l.foldl (fun x g => g x) x)) := by
          intro l
          induction l with
          | nil => intro hl x; exact .rfl
          | cons g l ih =>
            intro hl x
            exact (hstep g (hl (List.mem_cons_self)) x).trans
              (ih (fun a ha => hl (List.mem_cons_of_mem g ha)) (g x))
        rw [← hd]
        exact hreach gs (fun _ h => h) d

theorem isVertex_rightmostLeaf {t : PlaneTree} (u : t.Vertex) :
    t.IsVertex (u.1 ++ rightmostLeafAddress (subtree u)) := by
  refine ⟨leaf, ?_⟩
  rw [fringe?_append, fringe_subtree, Option.bind_some, fringe_rightmostLeafAddress]

theorem isLeaf_rightmostLeaf {t : PlaneTree} (u : t.Vertex) :
    t.IsLeaf (u.1 ++ rightmostLeafAddress (subtree u)) := by
  change t.fringe? _ = _
  rw [fringe?_append, fringe_subtree, Option.bind_some, fringe_rightmostLeafAddress]

/-- The rightmost-leaf representative of the expanded white corner at a DFS position. -/
def rightmostLeafProjection (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    LeafVertex L.tree :=
  let u := L.tree.dfsEquiv j
  ⟨⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩,
    isLeaf_rightmostLeaf u⟩

def sourceCorner (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) :
    Fin L.tree.size := ⟨i.1, by omega⟩

abbrev ExpandedWhiteVertex (t : PlaneTree) :=
  {u : t.Vertex // Even u.1.length}

def jsWhiteLeafEquiv (t : PlaneTree) :
    ExpandedWhiteVertex t ≃ LeafVertex (jsCollapseEven t) :=
  (Equiv.ofBijective (jsVertexMap t) (jsVertexMap_bijective t)).subtypeEquiv
    (isLeaf_jsVertexMap_iff t)

def expandedLeafEquiv (t : PlaneTree) :
    ExpandedWhiteVertex (jsExpandEven t) ≃ LeafVertex t :=
  (jsWhiteLeafEquiv (jsExpandEven t)).trans
    (Equiv.cast (congrArg LeafVertex (jsCollapseEven_jsExpandEven t)))

-- The complete address contour, by the fold from BGW.Tree.ContourVertices.
def mobileContour : PlaneTree → List (List ℕ) := PlaneTree.vertexContour

theorem mobileContour_length (t : PlaneTree) :
    (mobileContour t).length = 2 * (t.size - 1) + 1 := by
  exact PlaneTree.length_vertexContour t

theorem mobileContour_white_bound (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    2 * j.1 < (mobileContour (jsExpandEven L.tree)).length := by
  rw [mobileContour_length, size_jsExpandEven]
  have hj := j.2
  omega

theorem mobileContour_white_get (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    let a := (mobileContour (jsExpandEven L.tree))[2 * j.1]'(mobileContour_white_bound L j)
    (jsExpandEven L.tree).IsVertex a ∧ Even a.length := by
  dsimp only
  constructor
  · exact (mem_vertexContour_iff _ _).mp (List.getElem_mem _)
  · have h := vertexContour_parity (jsExpandEven L.tree) (2 * j.1) (mobileContour_white_bound L j)
    change Even ((jsExpandEven L.tree).vertexContour[2 * j.1]'(
      mobileContour_white_bound L j)).length
    rw [Nat.even_iff]
    omega

def expandedWhiteCorner (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    ExpandedWhiteVertex (jsExpandEven L.tree) :=
  ⟨⟨(mobileContour (jsExpandEven L.tree))[2 * j.1]'(mobileContour_white_bound L j),
      (mobileContour_white_get L j).1⟩, (mobileContour_white_get L j).2⟩

/-- The leaf associated by JS collapse to a visit of the expanded white contour. -/
def bdgjsWhiteContourLeaf (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    LeafVertex L.tree :=
  expandedLeafEquiv L.tree (expandedWhiteCorner L j)

theorem leafCast_address {t s : PlaneTree} (h : t = s) (u : LeafVertex t) :
    (Equiv.cast (congrArg LeafVertex h) u).1.1 = u.1.1 := by
  subst s
  rfl

/-- JS identifies white contour position `j` with the rightmost leaf at DFS position `j`. -/
theorem bdgjs_whiteContour_projection (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    bdgjsWhiteContourLeaf L j = rightmostLeafProjection L j := by
  have h := jsEvenAddress_whiteAddresses (jsExpandEven L.tree)
  rw [jsCollapseEven_jsExpandEven] at h
  have he := congrArg (fun l : List (List ℕ) => l[j.1]?) h
  have hidx : 2 * j.1 < (jsExpandEven L.tree).vertexContour.length :=
    mobileContour_white_bound L j
  rw [List.getElem?_map, getElem?_whiteAddresses, List.getElem?_eq_getElem hidx] at he
  rw [projectedDFS, List.getElem?_map, getElem?_vertices_dfsEquiv L.tree j] at he
  simp only [Option.map_some, Option.some.injEq] at he
  apply Subtype.ext
  apply Subtype.ext
  change (Equiv.cast (congrArg LeafVertex (jsCollapseEven_jsExpandEven L.tree))
    (jsWhiteLeafEquiv (jsExpandEven L.tree) (expandedWhiteCorner L j))).1.1 =
      (L.tree.dfsEquiv j).1 ++ rightmostLeafAddress (subtree (L.tree.dfsEquiv j))
  rw [leafCast_address (jsCollapseEven_jsExpandEven L.tree)]
  change jsEvenAddress (jsExpandEven L.tree) ((jsExpandEven L.tree).vertexContour[2 * j.1]'hidx) = _
  simpa only [projectedAddress, fringe_subtree (L.tree.dfsEquiv j), Option.map_some,
    Option.getD_some] using he

theorem label_rightmostLeaf_aux (L : WellLabelledPlaneTree) (t : PlaneTree) :
    ∀ (u : L.tree.Vertex), subtree u = t →
      L.label ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ =
        L.label u := by
  induction t with
  | node ts ih =>
    intro u hu
    cases ts using List.reverseRecOn with
    | nil =>
      have hac : rightmostLeafAddress (subtree u) = [] := by rw [hu]; rfl
      exact congrArg L.label (Subtype.ext (by simp [hac]))
    | append_singleton ts t =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, hu]
      let v := childVertex u ⟨ts.length, by omega⟩
      have hfr : L.tree.fringe? v.1 = some t := by
        change L.tree.fringe? (u.1 ++ [ts.length]) = _
        rw [fringe?_append, fringe_subtree, hu, Option.bind_some, fringe?_node_cons]
        simp
      have hv : subtree v = t := by
        rw [fringe_subtree] at hfr
        exact Option.some.inj hfr
      have hlast : L.label v = L.label u := by
        have hp : 0 < outdegree u := by omega
        have he : (⟨ts.length, by omega⟩ : Fin (outdegree u)) =
            ⟨outdegree u - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        dsimp only [v]
        rw [he]
        exact L.label_last u hp
      refine Eq.trans (congrArg L.label (Subtype.ext ?_))
        ((ih t (by simp) v hv).trans hlast)
      change u.1 ++ rightmostLeafAddress (subtree u) =
        (u.1 ++ [ts.length]) ++ rightmostLeafAddress (subtree v)
      rw [hu, hv, rightmostLeafAddress_node, List.append_assoc]
      rfl

theorem label_rightmostLeaf (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    L.label ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ =
      L.label u := label_rightmostLeaf_aux L (subtree u) u rfl

/-- The white contour has the same label as the corresponding DFS position. -/
theorem bdgjs_whiteContour_label (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    L.label (bdgjsWhiteContourLeaf L j).1 =
      L.label (L.tree.dfsEquiv j) := by
  rw [bdgjs_whiteContour_projection]
  exact label_rightmostLeaf L _

theorem vertices_last_rightmostLeaf (t : PlaneTree) :
    t.vertices.getLast? = some (rightmostLeafAddress t) := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts t =>
      rw [vertices_node, List.mapIdx_concat, List.flatten_append, List.flatten_singleton,
        ← List.cons_append, List.getLast?_append, List.getLast?_map, ih t (by simp),
        rightmostLeafAddress_node]
      rfl

theorem dfs_terminal_rightmostLeaf (t : PlaneTree) :
    (t.dfsEquiv ⟨t.size - 1, by have hs := t.size_pos; omega⟩).1 =
      rightmostLeafAddress t := by
  have h := vertices_last_rightmostLeaf t
  rw [List.getLast?_eq_getElem?, length_vertices] at h
  exact Option.some.inj ((getElem?_vertices_dfsEquiv t
    ⟨t.size - 1, by have hs := t.size_pos; omega⟩).symm.trans h)

/-- The terminal DFS corner has the same rightmost-leaf projection as corner zero. -/
theorem rightmostLeafProjection_terminal (L : WellLabelledPlaneTree) :
    rightmostLeafProjection L ⟨L.tree.size - 1, by
      have hs := L.tree.size_pos; omega⟩ =
      rightmostLeafProjection L ⟨0, L.tree.size_pos⟩ := by
  let t := L.tree
  let u := t.dfsEquiv ⟨t.size - 1, by have hs := t.size_pos; omega⟩
  let v := t.dfsEquiv ⟨0, t.size_pos⟩
  have hu : u.1 = rightmostLeafAddress t := dfs_terminal_rightmostLeaf t
  have hv : v.1 = [] := dfsEquiv_zero_val t
  have hsubU : subtree u = leaf := by
    have h := fringe_subtree u
    rw [hu, fringe_rightmostLeafAddress] at h
    exact (Option.some.inj h).symm
  have hsubV : subtree v = t := by
    have h := fringe_subtree v
    rw [hv, fringe?_nil] at h
    exact (Option.some.inj h).symm
  apply Subtype.ext
  apply Subtype.ext
  change u.1 ++ rightmostLeafAddress (subtree u) =
    v.1 ++ rightmostLeafAddress (subtree v)
  rw [hu, hv, hsubU, hsubV]
  change rightmostLeafAddress t ++ [] = [] ++ rightmostLeafAddress t
  simp

def whiteContourLeaf (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) : LeafVertex L.tree :=
  bdgjsWhiteContourLeaf L (sourceCorner L i)

def whiteContourLabel (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) : ℤ :=
  L.label (whiteContourLeaf L i).1

def cyclicWhiteContour (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) : List (Fin (L.tree.size - 1)) :=
  (List.range (L.tree.size - 1)).map fun s =>
    ⟨(i.1 + 1 + s) % (L.tree.size - 1), Nat.mod_lt _ (by have hi := i.2; omega)⟩

/-- The first strictly later label-descent corner on the expanded white contour. -/
def bdgjsSuccessor (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) :
    Option (Fin (L.tree.size - 1)) :=
  if whiteContourLabel L i = minLabel L then none else
    (cyclicWhiteContour L i).find? fun j =>
      decide (whiteContourLabel L j = whiteContourLabel L i - 1)

def minimumSourceFind (L : WellLabelledPlaneTree) : Option (Fin (L.tree.size - 1)) :=
  (List.finRange (L.tree.size - 1)).find? fun i =>
    decide (whiteContourLabel L i = minLabel L)

theorem minimumSourceFind_isSome (L : WellLabelledPlaneTree)
    (h : 1 < L.tree.size) : (minimumSourceFind L).isSome := by
  have hmem := Finset.min'_mem (labelRange L) (labelRange_nonempty L)
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
  let j := L.tree.dfsEquiv.symm u
  have hj : L.label (bdgjsWhiteContourLeaf L j).1 = minLabel L := by
    rw [bdgjs_whiteContour_label, Equiv.apply_symm_apply]
    exact hu
  unfold minimumSourceFind
  apply List.find?_isSome.mpr
  by_cases hlt : j.1 < L.tree.size - 1
  · exact ⟨⟨j.1, hlt⟩, List.mem_finRange _, decide_eq_true hj⟩
  · have hval : j.1 = L.tree.size - 1 := by have hb := j.2; omega
    refine ⟨⟨0, by omega⟩, List.mem_finRange _, decide_eq_true ?_⟩
    change L.label (bdgjsWhiteContourLeaf L ⟨0, L.tree.size_pos⟩).1 = minLabel L
    have he : j = ⟨L.tree.size - 1, by omega⟩ := Fin.ext hval
    rw [bdgjs_whiteContour_projection, ← rightmostLeafProjection_terminal]
    rw [bdgjs_whiteContour_projection, he] at hj
    exact hj

def minimumSource (L : WellLabelledPlaneTree) (h : 1 < L.tree.size) :
    Fin (L.tree.size - 1) := (minimumSourceFind L).get (minimumSourceFind_isSome L h)

theorem minimumSource_minimal (L : WellLabelledPlaneTree)
    (h : 1 < L.tree.size) : whiteContourLabel L (minimumSource L h) = minLabel L := by
  have he : minimumSourceFind L = some (minimumSource L h) :=
    Option.eq_some_of_isSome (minimumSourceFind_isSome L h)
  exact of_decide_eq_true (List.find?_some
    (p := fun i => decide (whiteContourLabel L i = minLabel L)) he)

def addressLabel (L : WellLabelledPlaneTree) (a : List ℕ) : ℤ := by
  classical
  exact if h : L.tree.IsVertex a then L.label ⟨a, h⟩ else 0

theorem addressLabel_of_vertex (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    addressLabel L u.1 = L.label u := dite_eq_left u.2

theorem dfs_addresses_label_chain (L : WellLabelledPlaneTree) (t : PlaneTree) :
    ∀ a, L.tree.fringe? a = some t →
      (t.vertices.map (a ++ ·)).IsChain (fun u v => addressLabel L v ≥ addressLabel L u - 1) := by
  induction t with
  | node ts ih =>
    intro a ha
    let u : L.tree.Vertex := ⟨a, ⟨node ts, ha⟩⟩
    have hsub : subtree u = node ts := Option.some.inj ((fringe_subtree u).symm.trans ha)
    have hdegree : outdegree u = ts.length := by simp [outdegree, hsub]
    let block (i : ℕ) (s : PlaneTree) := s.vertices.map ((a ++ [i]) ++ ·)
    let blocks := [a] :: ts.mapIdx block
    have hflatten : ((node ts).vertices.map (a ++ ·)) = blocks.flatten := by
      simp only [vertices_node, blocks, List.map_cons, List.append_nil, List.map_flatten,
        List.flatten_cons, List.singleton_append]
      congr 1
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, block,
        Function.comp_def, List.append_assoc, List.singleton_append]
    have hhead (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).head? = some (a ++ [i]) := by
      have h (s : PlaneTree) : s.vertices.head? = some [] := by cases s; simp
      simp [block, List.head?_map, h]
    have hlast (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).getLast? = some ((a ++ [i]) ++ rightmostLeafAddress ts[i]) := by
      simp [block, List.getLast?_map, vertices_last_rightmostLeaf]
    have hchild (i : ℕ) (hi : i < ts.length) :
        L.tree.fringe? (a ++ [i]) = some ts[i] := by
      rw [fringe?_append, ha, Option.bind_some, fringe?_node_cons,
        List.getElem?_eq_getElem hi]
      rfl
    have hchildLabel (i : ℕ) (hi : i < ts.length) :
        addressLabel L (a ++ [i]) = L.label (childVertex u ⟨i, by omega⟩) :=
      addressLabel_of_vertex L (childVertex u ⟨i, by omega⟩)
    have hlastLabel (i : ℕ) (hi : i < ts.length) :
        addressLabel L ((a ++ [i]) ++ rightmostLeafAddress ts[i]) =
          L.label (childVertex u ⟨i, by omega⟩) := by
      let v := childVertex u ⟨i, by omega⟩
      have hv : subtree v = ts[i] :=
        Option.some.inj ((fringe_subtree v).symm.trans (hchild i hi))
      rw [← hv]
      change addressLabel L (v.1 ++ rightmostLeafAddress (subtree v)) = L.label v
      exact (addressLabel_of_vertex L
        ⟨v.1 ++ rightmostLeafAddress (subtree v), isVertex_rightmostLeaf v⟩).trans
          (label_rightmostLeaf L v)
    have hne : [] ∉ blocks := by
      intro hb
      rcases List.mem_cons.mp hb with he | he
      · simp at he
      · obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp he
        have hh := hhead i hi
        rw [heq] at hh
        simp at hh
    rw [hflatten]
    apply (List.isChain_flatten hne).mpr
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.IsChain.singleton a
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        exact ih ts[i] (List.getElem_mem hi) _ (hchild i hi)
    · apply List.isChain_iff_getElem.mpr
      intro i hi x hx y hy
      have hi' : i < ts.length := by simpa [blocks] using hi
      have hy' : y = a ++ [i] := by
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hhead i hi'] at hy
        simpa [eq_comm] using hy
      subst y
      cases i with
      | zero =>
        change x ∈ (some a : Option (List ℕ)) at hx
        have hx' : x = a := by simpa [eq_comm] using hx
        subst x
        rw [hchildLabel 0 hi', addressLabel_of_vertex L u]
        exact L.label_first u (by omega)
      | succ i =>
        have hi₀ : i < ts.length := by omega
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hlast i hi₀] at hx
        have hx' : x = (a ++ [i]) ++ rightmostLeafAddress ts[i] := by simpa [eq_comm] using hx
        subst x
        rw [hchildLabel (i + 1) hi', hlastLabel i hi₀]
        exact L.label_step u i (by omega)

theorem whiteContourLabel_succ (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) :
    L.label (bdgjsWhiteContourLeaf L ⟨i.1 + 1, by omega⟩).1 ≥ whiteContourLabel L i - 1 := by
  have hc : L.tree.vertices.IsChain (fun u v => addressLabel L v ≥ addressLabel L u - 1) := by
    simpa using dfs_addresses_label_chain L L.tree [] rfl
  let a : Fin L.tree.size := sourceCorner L i
  let b : Fin L.tree.size := ⟨i.1 + 1, by omega⟩
  have h := List.isChain_iff_getElem.mp hc i.1 (by rw [length_vertices]; omega)
  have ha : L.tree.vertices[i.1]'(by rw [length_vertices]; omega) = (L.tree.dfsEquiv a).1 :=
    (dfsEquiv_apply_val L.tree a).symm
  have hb : L.tree.vertices[i.1 + 1]'(by rw [length_vertices]; omega) =
      (L.tree.dfsEquiv b).1 := (dfsEquiv_apply_val L.tree b).symm
  rw [ha, hb, addressLabel_of_vertex, addressLabel_of_vertex] at h
  change L.label (bdgjsWhiteContourLeaf L b).1 ≥ L.label (bdgjsWhiteContourLeaf L a).1 - 1
  rwa [bdgjs_whiteContour_label, bdgjs_whiteContour_label]

theorem whiteContourLabel_cyclic_step (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) :
    whiteContourLabel L ⟨(i.1 + 1) % (L.tree.size - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ≥
      whiteContourLabel L i - 1 := by
  let next : Fin (L.tree.size - 1) :=
    ⟨(i.1 + 1) % (L.tree.size - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  change L.label (bdgjsWhiteContourLeaf L (sourceCorner L next)).1 ≥ whiteContourLabel L i - 1
  have h := whiteContourLabel_succ L i
  by_cases hi : i.1 + 1 < L.tree.size - 1
  · have he : sourceCorner L next = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rwa [he]
  · have hlast : i.1 + 1 = L.tree.size - 1 := by omega
    have he : (⟨i.1 + 1, by omega⟩ : Fin L.tree.size) =
        ⟨L.tree.size - 1, by omega⟩ := Fin.ext hlast
    have hnext : sourceCorner L next = ⟨0, L.tree.size_pos⟩ :=
      Fin.ext (by change (i.1 + 1) % (L.tree.size - 1) = 0; rw [hlast, Nat.mod_self])
    rw [he, bdgjs_whiteContour_projection, rightmostLeafProjection_terminal,
      ← bdgjs_whiteContour_projection] at h
    rwa [hnext]

/-- Precisely the minimum-labelled source corners are sent to the distinguished point. -/
theorem bdgjsSuccessor_none_iff (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) :
    bdgjsSuccessor L i = none ↔
      L.label (bdgjsWhiteContourLeaf L ⟨i.1, by omega⟩).1 = minLabel L := by
  have hdef : L.label (bdgjsWhiteContourLeaf L ⟨i.1, by omega⟩).1 =
      whiteContourLabel L i := rfl
  rw [hdef]
  by_cases hi : whiteContourLabel L i = minLabel L
  · simp [bdgjsSuccessor, hi]
  · rw [bdgjsSuccessor, ite_eq_right hi, iff_false_intro hi, iff_false]
    intro hnone
    have hN : 0 < L.tree.size - 1 := by have h := i.2; omega
    let j := minimumSource L (by omega)
    have hj : whiteContourLabel L j = minLabel L := minimumSource_minimal L (by omega)
    have hle : minLabel L ≤ whiteContourLabel L i := by
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨(whiteContourLeaf L i).1, Finset.mem_univ _, rfl⟩
    let f (k : ℕ) : ℤ := whiteContourLabel L
      ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
    have hf0 : f 0 = whiteContourLabel L i := by simp [f, Nat.mod_eq_of_lt i.2]
    have hf (k : ℕ) : f (k + 1) ≥ f k - 1 := by
      have h := whiteContourLabel_cyclic_step L
        ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
      simpa only [f, Nat.mod_add_mod, Nat.add_assoc] using h
    let k := (j.1 + (L.tree.size - 1) - i.1) % (L.tree.size - 1)
    have hk : k < L.tree.size - 1 := Nat.mod_lt _ hN
    have he : ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩ = j := by
      apply Fin.ext
      dsimp only [k]
      rw [Nat.add_mod_mod, show i.1 + (j.1 + (L.tree.size - 1) - i.1) =
        j.1 + (L.tree.size - 1) by have hib := i.2; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    have hfk : f k < f 0 := by
      rw [hf0]
      change whiteContourLabel L ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩ < _
      rw [he, hj]
      omega
    have hex : ∃ k, f k < f 0 := ⟨k, hfk⟩
    let r := Nat.find hex
    have hr : f r < f 0 := Nat.find_spec hex
    have hrle : r ≤ k := Nat.find_min' hex hfk
    have hrp : 0 < r := by
      by_contra! h
      have heq : r = 0 := by omega
      rw [heq] at hr
      exact lt_irrefl _ hr
    have hprev : f 0 ≤ f (r - 1) :=
      not_lt.mp (Nat.find_min hex (by change r - 1 < r; omega))
    have hdrop := hf (r - 1)
    rw [show r - 1 + 1 = r by omega] at hdrop
    apply List.find?_eq_none.mp hnone ⟨(i.1 + r) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
    · apply List.mem_map.mpr
      refine ⟨r - 1, List.mem_range.mpr (by omega), Fin.ext ?_⟩
      change (i.1 + 1 + (r - 1)) % (L.tree.size - 1) = _
      congr 1
      omega
    · apply decide_eq_true
      change f r = whiteContourLabel L i - 1
      omega

theorem internalSource_bound (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : (L.tree.dfsEquiv.symm u.1).1 < L.tree.size - 1 := by
  let j := L.tree.dfsEquiv.symm u.1
  by_contra! h
  have hlast : j = ⟨L.tree.size - 1, by have hs := L.tree.size_pos; omega⟩ := Fin.ext (by
    change j.1 = L.tree.size - 1
    change L.tree.size - 1 ≤ j.1 at h
    have hj := j.2
    omega)
  have hu : u.1.1 = rightmostLeafAddress L.tree := by
    have hdu : L.tree.dfsEquiv j = u.1 := Equiv.apply_symm_apply _ _
    rw [← hdu, hlast]
    exact dfs_terminal_rightmostLeaf L.tree
  have hleaf : subtree u.1 = leaf := by
    have hf := fringe_subtree u.1
    rw [hu, fringe_rightmostLeafAddress] at hf
    exact (Option.some.inj hf).symm
  have hd := u.2
  simp [outdegree, hleaf, PlaneTree.leaf] at hd

/-- Independent local bridge choices at all internal vertices of a shape. -/
abbrev BridgeChoices (t : PlaneTree) := ∀ u : InternalVertex t, LabelBridge (outdegree u.1)

def choiceIncrement {t : PlaneTree} (b : BridgeChoices t) (u : t.Vertex)
    (k i : ℕ) : ℤ := by
  classical
  exact if hu : t.IsVertex (u.1.take k) then
    let v : t.Vertex := ⟨u.1.take k, hu⟩
    if hi : i < outdegree v then
      (b ⟨v, by omega⟩).value
        ⟨i + 1, by change i + 1 < outdegree v + 1; omega⟩
    else 0
  else 0

/-- Reconstruct a root-zero label by summing selected bridge increments along each address. -/
def labelOfChoices {t : PlaneTree} (b : BridgeChoices t) (u : t.Vertex) : ℤ :=
  (u.1.mapIdx fun k i => choiceIncrement b u k i).sum

theorem labelOfChoices_root {t : PlaneTree} (b : BridgeChoices t) :
    labelOfChoices b ⟨[], isVertex_nil t⟩ = 0 := by
  simp [labelOfChoices]

def incrementAtPrefix {t : PlaneTree} (b : BridgeChoices t)
    (a : List ℕ) (i : ℕ) : ℤ := by
  classical
  exact if ha : t.IsVertex a then
    let v : t.Vertex := ⟨a, ha⟩
    if hi : i < outdegree v then
      (b ⟨v, by omega⟩).value ⟨i + 1, by change i + 1 < outdegree v + 1; omega⟩
    else 0
  else 0

theorem choiceIncrement_eq_prefix {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (k i : ℕ) :
    choiceIncrement b u k i = incrementAtPrefix b (u.1.take k) i := rfl

theorem labelOfChoices_child {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (i : Fin (outdegree u)) :
    labelOfChoices b (childVertex u i) =
      labelOfChoices b u + (b ⟨u, Nat.zero_lt_of_lt i.2⟩).value i.succ := by
  let v := childVertex u i
  change ((u.1 ++ [i.1]).mapIdx (fun k j => choiceIncrement b v k j)).sum = _
  rw [List.mapIdx_concat, List.sum_append, List.sum_singleton]
  have hmap : u.1.mapIdx (fun k j => choiceIncrement b v k j) =
      u.1.mapIdx (fun k j => choiceIncrement b u k j) := by
    apply List.ext_getElem (by simp)
    intro k hk _
    have hkle : k ≤ u.1.length := by simp only [List.length_mapIdx] at hk; omega
    simp only [List.getElem_mapIdx]
    have ht : v.1.take k = u.1.take k := List.take_append_of_le_length hkle
    rw [choiceIncrement_eq_prefix, choiceIncrement_eq_prefix, ht]
  rw [hmap]
  change labelOfChoices b u + choiceIncrement b v u.1.length i.1 = _
  congr 1
  have htake : v.1.take u.1.length = u.1 := List.take_left
  rw [choiceIncrement_eq_prefix, htake]
  unfold incrementAtPrefix
  rw [dite_eq_left u.2]
  exact dite_eq_left i.2

theorem labelOfChoices_first {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (h : 0 < outdegree u) :
    labelOfChoices b (childVertex u ⟨0, h⟩) ≥ labelOfChoices b u - 1 := by
  rw [labelOfChoices_child]
  let i : Fin (outdegree u) := ⟨0, h⟩
  have hs := (b ⟨u, h⟩).step i
  rw [show i.castSucc = 0 from rfl, (b ⟨u, h⟩).start] at hs
  change _ ≤ labelOfChoices b u + (b ⟨u, h⟩).value i.succ
  omega

theorem labelOfChoices_step {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (i : ℕ) (hi : i + 1 < outdegree u) :
    labelOfChoices b (childVertex u ⟨i + 1, hi⟩) ≥
      labelOfChoices b (childVertex u ⟨i, by omega⟩) - 1 := by
  rw [labelOfChoices_child, labelOfChoices_child]
  let j : Fin (outdegree u) := ⟨i + 1, hi⟩
  let k : Fin (outdegree u) := ⟨i, by omega⟩
  have hs := (b ⟨u, by omega⟩).step j
  change (b ⟨u, by omega⟩).value j.succ ≥ (b ⟨u, by omega⟩).value k.succ - 1 at hs
  change labelOfChoices b u + (b ⟨u, by omega⟩).value j.succ ≥
    labelOfChoices b u + (b ⟨u, by omega⟩).value k.succ - 1
  omega

theorem labelOfChoices_last {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (h : 0 < outdegree u) :
    labelOfChoices b (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) =
      labelOfChoices b u := by
  rw [labelOfChoices_child]
  let i : Fin (outdegree u) := ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  change labelOfChoices b u + (b ⟨u, h⟩).value i.succ = _
  have hi : i.succ = Fin.last (outdegree u) := Fin.ext (by
    change outdegree u - 1 + 1 = outdegree u
    omega)
  rw [hi, (b ⟨u, h⟩).finish, add_zero]

theorem card_labelBridge_zero : Nat.card (LabelBridge 0) = 1 := by
  let _ : Subsingleton (LabelBridge 0) :=
    ⟨fun b c => by
      have he : b.value = c.value := by
        funext i
        obtain rfl : i = 0 := Fin.ext (by have hi := i.2; change i.1 = 0; omega)
        exact b.start.trans c.start.symm
      cases b
      cases c
      cases he
      rfl⟩
  exact Nat.card_unique

def degreeAtAddress (t : PlaneTree) (a : List ℕ) : ℕ :=
  ((t.fringe? a).map PlaneTree.rootDegree).getD 0

theorem degrees_eq_map_address (t : PlaneTree) :
    t.degrees = t.vertices.map (degreeAtAddress t) := by
  induction t with
  | node ts ih =>
    rw [degrees_node, vertices_node, List.map_cons, List.map_flatten]
    have hroot : degreeAtAddress (node ts) [] = ts.length := by
      simp [degreeAtAddress]
    rw [hroot]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi _
    have hit : i < ts.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, ih _ (List.getElem_mem hit)]
    apply List.map_congr_left
    intro a _
    rw [Function.comp_apply]
    simp [degreeAtAddress, List.getElem?_eq_getElem hit]

theorem weight_eq_prod_outdegree (t : PlaneTree) (w : ℕ → ℝ≥0∞) :
    t.weight w = ∏ u : t.Vertex, w (outdegree u) := by
  have hf : t.vertices.map (fun a => w (degreeAtAddress t a)) =
      List.ofFn (fun i : Fin t.size => w (outdegree (t.dfsEquiv i))) := by
    apply List.ext_getElem (by simp [length_vertices])
    intro i hi hi'
    let j : Fin t.size := ⟨i, by simpa using hi'⟩
    have hit : i < t.vertices.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    change w (degreeAtAddress t (t.vertices[i]'hit)) = w (outdegree (t.dfsEquiv j))
    rw [← show (t.dfsEquiv j).1 = t.vertices[i]'hit from dfsEquiv_apply_val t j]
    simp [degreeAtAddress, fringe_subtree, outdegree]
  rw [PlaneTree.weight, degrees_eq_map_address, List.map_map, Function.comp_def, hf,
    List.prod_ofFn]
  exact Equiv.prod_comp t.dfsEquiv (fun u => w (outdegree u))

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxInsertion.
/-!
# Dart rotation by contour corner insertion

The incoming arcs of each corner are ordered by cyclic distance, followed by its source dart.
The vertex rotation concatenates these corner lists and reverses the order at the point.
-/

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)
namespace GrowthFragmentationMartingales.P61.Mobile

def pairedDart {N : ℕ} (d : Fin (2 * N)) : Fin (2 * N) :=
  if hd : d.1 % 2 = 0 then
    ⟨d.1 + 1, by have hd' := d.2; omega⟩
  else
    ⟨d.1 - 1, by have hd' := d.2; omega⟩

theorem pairedDart_involutive (N : ℕ) : Function.Involutive (@pairedDart N) := by
  intro d
  by_cases hd : d.1 % 2 = 0
  · have hodd : (d.1 + 1) % 2 ≠ 0 := by omega
    apply Fin.ext
    simp [pairedDart, hd, hodd]
  · have hodd : d.1 % 2 = 1 := by omega
    have heven : (d.1 - 1) % 2 = 0 := by omega
    apply Fin.ext
    simp [pairedDart, hodd, heven]
    omega

theorem pairedDart_bijective (N : ℕ) : Function.Bijective (@pairedDart N) :=
  (pairedDart_involutive N).bijective

def pairedDartPerm (N : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  Equiv.ofBijective pairedDart (pairedDart_bijective N)

def sourceDart {N : ℕ} (i : Fin N) : Fin (2 * N) :=
  ⟨2 * i.1, by omega⟩

def targetDart {N : ℕ} (i : Fin N) : Fin (2 * N) :=
  ⟨2 * i.1 + 1, by omega⟩

def cellSource {n K : ℕ} (T : LabelledMobileCell n K) :
    Fin (n - 1) → Fin (T.1.tree.size - 1) :=
  Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1.symm)

def cellSuccessor {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    Option (Fin (n - 1)) :=
  (bdgjsSuccessor T.1 (cellSource T i)).map
    (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1))

def cellCorner {n K : ℕ} (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    Option (Fin (n - 1)) :=
  let i : Fin (n - 1) := ⟨d.1 / 2, by have hd := d.2; omega⟩
  if d.1 % 2 = 0 then some i else cellSuccessor T i

def cellDartVertex {n K : ℕ} (T : LabelledMobileCell n K)
    (d : Fin (2 * (n - 1))) : Option (LeafVertex T.1.tree) :=
  (cellCorner T d).map (fun j => whiteContourLeaf T.1 (cellSource T j))

-- Within a target wedge the nearest incoming arc is innermost. The source dart follows
-- the incoming darts. The cyclic order of white wedges is their expanded-contour order.
def cornerDarts {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    List (Fin (2 * (n - 1))) :=
  let preceding : List (Fin (n - 1)) :=
    (List.range (n - 1)).map fun k =>
      ⟨(j.1 + (n - 1) - 1 - k) % (n - 1), Nat.mod_lt _ (by have hj := j.2; omega)⟩
  ((preceding.filter fun i => cellSuccessor T i == some j).map targetDart) ++ [sourceDart j]

def insertedVertexDarts {n K : ℕ} (_hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (w : Option (LeafVertex T.1.tree)) : List (Fin (2 * (n - 1))) := by
  classical
  exact match w with
    | none => ((List.finRange (n - 1)).filter fun i => (cellSuccessor T i).isNone).reverse.map
        targetDart
    | some u => ((List.finRange (n - 1)).flatMap (cornerDarts T)).filter fun d =>
        decide (cellDartVertex T d = some u)

def cyclicListSuccessor {D : ℕ} (l : List (Fin D)) (d : Fin D) : Fin D :=
  match l.dropWhile (fun e => e != d) with
  | _ :: e :: _ => e
  | [_] => l.head?.getD d
  | _ => d

def insertedCornerSuccessor {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (d : Fin (2 * (n - 1))) : Fin (2 * (n - 1)) :=
  cyclicListSuccessor (insertedVertexDarts hn T (cellDartVertex T d)) d

theorem cellCorner_source {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    cellCorner T (sourceDart i) = some i := by
  have hi : ((2 * i.1) / 2 : ℕ) = i.1 := by omega
  have he : (sourceDart i).1 % 2 = 0 := by change (2 * i.1) % 2 = 0; omega
  unfold cellCorner
  rw [ite_eq_left he, Option.some.injEq]
  exact Fin.ext hi

theorem cellCorner_target {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    cellCorner T (targetDart i) = cellSuccessor T i := by
  have hi : ((2 * i.1 + 1) / 2 : ℕ) = i.1 := by omega
  have he : (targetDart i).1 % 2 ≠ 0 := by change (2 * i.1 + 1) % 2 ≠ 0; omega
  unfold cellCorner
  rw [ite_eq_right he]
  exact congrArg (cellSuccessor T) (Fin.ext hi)

theorem source_or_target {N : ℕ} (d : Fin (2 * N)) :
    ∃ i : Fin N, d = sourceDart i ∨ d = targetDart i := by
  let i : Fin N := ⟨d.1 / 2, by have h := d.2; omega⟩
  refine ⟨i, ?_⟩
  by_cases h : d.1 % 2 = 0
  · exact Or.inl (Fin.ext (by change d.1 = 2 * (d.1 / 2); omega))
  · exact Or.inr (Fin.ext (by change d.1 = 2 * (d.1 / 2) + 1; omega))

theorem sourceDart_injective (N : ℕ) : Function.Injective (@sourceDart N) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2 * i.1 = 2 * j.1 at he
  exact Fin.ext (by omega)

theorem targetDart_injective (N : ℕ) : Function.Injective (@targetDart N) := by
  intro i j h
  have he := congrArg Fin.val h
  change 2 * i.1 + 1 = 2 * j.1 + 1 at he
  exact Fin.ext (by omega)

theorem targetDart_ne_sourceDart {N : ℕ} (i j : Fin N) :
    targetDart i ≠ sourceDart j := by
  intro h
  have he := congrArg Fin.val h
  change 2 * i.1 + 1 = 2 * j.1 at he
  omega

def precedingCorner {N : ℕ} (j k : Fin N) : Fin N :=
  ⟨(j.1 + N - 1 - k.1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

theorem precedingCorner_involutive {N : ℕ} (j : Fin N) :
    Function.Involutive (precedingCorner j) := by
  intro k
  have hj := j.2
  have hk := k.2
  let A := j.1 + N - 1
  change (⟨(A - ((A - k.1) % N)) % N, _⟩ : Fin N) = k
  apply Fin.ext
  change (A - ((A - k.1) % N)) % N = k.1
  by_cases h : k.1 < j.1
  · have hNk : N ≤ A - k.1 := by dsimp only [A]; omega
    have hsub : A - k.1 - N < N := by dsimp only [A]; omega
    rw [Nat.mod_eq_sub_mod hNk, Nat.mod_eq_of_lt hsub]
    have hk' : A - (A - k.1 - N) = N + k.1 := by omega
    rw [hk', Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hk' : A - k.1 < N := by dsimp only [A]; omega
    rw [Nat.mod_eq_of_lt hk']
    have hsub : A - (A - k.1) = k.1 := by dsimp only [A]; omega
    rw [hsub, Nat.mod_eq_of_lt hk]

theorem cornerDarts_eq {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    cornerDarts T j =
      (((List.finRange (n - 1)).map (precedingCorner j)).filter
        (fun i => cellSuccessor T i == some j)).map targetDart ++ [sourceDart j] := by
  have h :
      (List.range (n - 1)).map (fun k =>
        (⟨(j.1 + (n - 1) - 1 - k) % (n - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :
          Fin (n - 1))) =
      (List.finRange (n - 1)).map (precedingCorner j) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    apply Fin.ext
    simp [precedingCorner]
  unfold cornerDarts
  rw [h]

theorem mem_cornerDarts_iff {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (d : Fin (2 * (n - 1))) :
    d ∈ cornerDarts T j ↔ cellCorner T d = some j := by
  have hmem (i : Fin (n - 1)) : i ∈ (List.finRange (n - 1)).map (precedingCorner j) :=
    List.mem_map.mpr ⟨precedingCorner j i, List.mem_finRange _,
      precedingCorner_involutive j i⟩
  obtain ⟨i, rfl | rfl⟩ := source_or_target d
  · rw [cellCorner_source, cornerDarts_eq, List.mem_append, List.mem_singleton,
      Option.some.injEq]
    have hnot : sourceDart i ∉ (((List.finRange (n - 1)).map (precedingCorner j)).filter
        (fun k => cellSuccessor T k == some j)).map targetDart := by
      intro h
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h
      exact targetDart_ne_sourceDart k i hk
    simp only [hnot, false_or]
    exact (sourceDart_injective (n - 1)).eq_iff
  · rw [cellCorner_target, cornerDarts_eq, List.mem_append, List.mem_singleton]
    simp only [targetDart_ne_sourceDart, or_false]
    constructor
    · intro h
      obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      obtain rfl := targetDart_injective (n - 1) he
      exact beq_iff_eq.mp (List.mem_filter.mp hk).2
    · intro h
      exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hmem i, beq_iff_eq.mpr h⟩, rfl⟩

theorem cornerDarts_nodup {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) : (cornerDarts T j).Nodup := by
  rw [cornerDarts_eq]
  apply List.Nodup.append
  · exact ((((List.nodup_finRange _).map
      (precedingCorner_involutive j).injective).filter _).map (targetDart_injective _))
  · exact List.nodup_singleton _
  · intro d hd hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact targetDart_ne_sourceDart i j (List.mem_singleton.mp hj)

theorem mem_insertedVertexDarts_iff {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (w : Option (LeafVertex T.1.tree)) (d : Fin (2 * (n - 1))) :
    d ∈ insertedVertexDarts hn T w ↔ cellDartVertex T d = w := by
  classical
  cases w with
  | none =>
    obtain ⟨i, rfl | rfl⟩ := source_or_target d
    · unfold insertedVertexDarts cellDartVertex
      rw [cellCorner_source]
      simp only [Option.map_some, reduceCtorEq, iff_false]
      intro h
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h
      exact targetDart_ne_sourceDart k i hk
    · unfold insertedVertexDarts cellDartVertex
      rw [cellCorner_target]
      simp only [List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
        true_and, (targetDart_injective _).eq_iff]
      cases h : cellSuccessor T i <;> simp [h]
  | some u =>
    unfold insertedVertexDarts
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    cases he : cellCorner T d with
    | none => simp [cellDartVertex, he] at h
    | some j =>
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, (mem_cornerDarts_iff T j d).mpr he⟩

theorem insertedVertexDarts_nodup {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (w : Option (LeafVertex T.1.tree)) :
    (insertedVertexDarts hn T w).Nodup := by
  classical
  cases w with
  | none =>
    apply List.Nodup.map (targetDart_injective _)
    exact List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
  | some u =>
    apply List.Nodup.filter
    apply List.nodup_flatMap.mpr
    refine ⟨fun j _ => cornerDarts_nodup T j, ?_⟩
    apply (List.nodup_finRange _).imp
    intro j k hjk d hj hk
    have h := (mem_cornerDarts_iff T j d).mp hj
    rw [(mem_cornerDarts_iff T k d).mp hk] at h
    exact hjk (Option.some.inj h).symm

theorem dropWhile_nextOr {N : ℕ} (l : List (Fin N)) (d r : Fin N) (hd : d ∈ l) :
    (match l.dropWhile (fun e => e != d) with
    | _ :: e :: _ => e
    | [_] => r
    | _ => d) = l.nextOr d r := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    by_cases he : d = x
    · subst x
      cases xs <;> simp
    · have hin : d ∈ xs := (List.mem_cons.mp hd).resolve_left he
      rw [List.nextOr_cons_of_ne _ _ _ _ he, List.dropWhile_cons_of_pos]
      · exact ih hin
      · simp [Ne.symm he]

theorem cyclicListSuccessor_eq_formPerm {D : ℕ} (l : List (Fin D))
    (hl : l.Nodup) (d : Fin D) (hd : d ∈ l) : cyclicListSuccessor l d = l.formPerm d := by
  rw [cyclicListSuccessor, dropWhile_nextOr l d _ hd, List.formPerm_apply_mem_eq_next hl d hd]
  cases l with
  | nil => simp at hd
  | cons a l => rfl

theorem insertedCornerSuccessor_eq_formPerm {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    insertedCornerSuccessor hn T d =
      (insertedVertexDarts hn T (cellDartVertex T d)).formPerm d := by
  apply cyclicListSuccessor_eq_formPerm _ (insertedVertexDarts_nodup hn T _)
  exact (mem_insertedVertexDarts_iff hn T _ _).mpr rfl

theorem insertedCornerSuccessor_preserves {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (d : Fin (2 * (n - 1))) :
    cellDartVertex T (insertedCornerSuccessor hn T d) = cellDartVertex T d := by
  apply (mem_insertedVertexDarts_iff hn T _ _).mp
  rw [insertedCornerSuccessor_eq_formPerm]
  apply List.formPerm_apply_mem_of_mem
  exact (mem_insertedVertexDarts_iff hn T _ _).mpr rfl

theorem insertedCornerSuccessor_bijective {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) : Function.Bijective (insertedCornerSuccessor hn T) := by
  have hi : Function.Injective (insertedCornerSuccessor hn T) := by
    intro a b h
    have hw : cellDartVertex T a = cellDartVertex T b := by
      rw [← insertedCornerSuccessor_preserves hn T a, h, insertedCornerSuccessor_preserves]
    rw [insertedCornerSuccessor_eq_formPerm, insertedCornerSuccessor_eq_formPerm, hw] at h
    exact (List.formPerm _).injective h
  exact ⟨hi, Finite.surjective_of_injective hi⟩

def insertedCornerPermutation {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    Equiv.Perm (Fin (2 * (n - 1))) :=
  Equiv.ofBijective (insertedCornerSuccessor hn T) (insertedCornerSuccessor_bijective hn T)

theorem bdgjsRawRotation_edge_involutive (m : ℕ) :
    ∀ d, pairedDartPerm m (pairedDartPerm m d) = d := by
  intro d
  change pairedDart (pairedDart d) = d
  exact pairedDart_involutive m d

theorem bdgjsRawRotation_edge_fixedPointFree (m : ℕ) :
    ∀ d, pairedDartPerm m d ≠ d := by
  intro d hd
  change pairedDart d = d at hd
  by_cases he : d.1 % 2 = 0
  · have hv := congrArg Fin.val hd
    simp [pairedDart, he] at hv
  · have hv := congrArg Fin.val hd
    simp [pairedDart, he] at hv
    omega

theorem paired_source {N : ℕ} (i : Fin N) :
    pairedDartPerm N (sourceDart i) = targetDart i := by
  change pairedDart (sourceDart i) = targetDart i
  apply Fin.ext
  simp [pairedDart, sourceDart, targetDart]

theorem paired_target {N : ℕ} (i : Fin N) :
    pairedDartPerm N (targetDart i) = sourceDart i := by
  rw [← paired_source]
  exact pairedDart_involutive N _

def endpointLabel (L : WellLabelledPlaneTree) : Option (LeafVertex L.tree) → ℤ
  | none => minLabel L - 1
  | some u => L.label u.1

theorem endpointLabel_dartStep {n K : ℕ} (_hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    endpointLabel T.1 (cellDartVertex T (sourceDart i)) =
      endpointLabel T.1 (cellDartVertex T (targetDart i)) + 1 := by
  rw [cellDartVertex, cellDartVertex, cellCorner_source, cellCorner_target]
  let j := cellSource T i
  change whiteContourLabel T.1 j =
    endpointLabel T.1 ((cellSuccessor T i).map
      (fun j => whiteContourLeaf T.1 (cellSource T j))) + 1
  cases hj : bdgjsSuccessor T.1 j with
  | none =>
    have h : whiteContourLabel T.1 j = minLabel T.1 :=
      (bdgjsSuccessor_none_iff T.1 j).mp hj
    simp [cellSuccessor, ← show j = cellSource T i from rfl, hj, endpointLabel, h]
  | some k =>
    have hk : whiteContourLabel T.1 k = whiteContourLabel T.1 j - 1 := by
      unfold bdgjsSuccessor at hj
      split_ifs at hj
      exact of_decide_eq_true (List.find?_some
        (p := fun a => decide (whiteContourLabel T.1 a = whiteContourLabel T.1 j - 1)) hj)
    have hcast : cellSource T (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) k) = k :=
      Fin.ext rfl
    simp only [cellSuccessor, ← show j = cellSource T i from rfl, hj, Option.map_some,
      hcast, endpointLabel]
    change _ = whiteContourLabel _ _ + 1
    omega

theorem parity_flip (a b : ℤ) (h : a = b + 1) :
    decide (b % 2 = 0) = !decide (a % 2 = 0) := by
  rw [← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem whiteContourLeaf_surjective (L : WellLabelledPlaneTree) (h : 1 < L.tree.size) :
    Function.Surjective (whiteContourLeaf L) := by
  intro u
  let j := L.tree.dfsEquiv.symm u.1
  have hf : subtree u.1 = leaf :=
    Option.some.inj ((fringe_subtree u.1).symm.trans u.2)
  have hu : bdgjsWhiteContourLeaf L j = u := by
    rw [bdgjs_whiteContour_projection]
    apply Subtype.ext
    apply Subtype.ext
    change (L.tree.dfsEquiv j).1 ++ rightmostLeafAddress (subtree (L.tree.dfsEquiv j)) = u.1.1
    dsimp only [j]
    rw [Equiv.apply_symm_apply, hf]
    exact List.append_nil _
  by_cases hj : j.1 < L.tree.size - 1
  · exact ⟨⟨j.1, hj⟩, hu⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have he : j = ⟨L.tree.size - 1, by omega⟩ := Fin.ext (by
      change j.1 = L.tree.size - 1
      have hj' := j.2
      omega)
    rw [he, bdgjs_whiteContour_projection, rightmostLeafProjection_terminal] at hu
    exact (bdgjs_whiteContour_projection L ⟨0, L.tree.size_pos⟩).trans hu

theorem endpoint_has_source {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (u : LeafVertex T.1.tree) :
    ∃ i, cellDartVertex T (sourceDart i) = some u := by
  obtain ⟨j, hj⟩ := whiteContourLeaf_surjective T.1 (by have h := T.2.1; omega) u
  let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) j
  refine ⟨i, ?_⟩
  have he : cellSource T i = j := Fin.ext rfl
  rw [cellDartVertex, cellCorner_source, Option.map_some, he, hj]

theorem point_has_target {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    ∃ d, cellDartVertex T d = none := by
  have hs : 1 < T.1.tree.size := by have h := T.2.1; omega
  let j := minimumSource T.1 hs
  let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) j
  have hij : cellSource T i = j := Fin.ext rfl
  have hj : whiteContourLabel T.1 j = minLabel T.1 := minimumSource_minimal T.1 hs
  have hnone : bdgjsSuccessor T.1 j = none := (bdgjsSuccessor_none_iff T.1 j).mpr hj
  refine ⟨targetDart i, ?_⟩
  rw [cellDartVertex, cellCorner_target, cellSuccessor, hij, hnone]
  rfl

theorem endpoint_eq_of_sameCycle {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    {a b : Fin (2 * (n - 1))} (h : (insertedCornerPermutation hn T).SameCycle a b) :
    cellDartVertex T a = cellDartVertex T b := by
  let p := insertedCornerPermutation hn T
  have hs (d) : cellDartVertex T (p d) = cellDartVertex T d :=
    insertedCornerSuccessor_preserves hn T d
  have hsi (d) : cellDartVertex T (p.symm d) = cellDartVertex T d := by
    rw [← hs (p.symm d), p.apply_symm_apply]
  obtain ⟨z, hz⟩ := h
  change (p ^ z) a = b at hz
  have hp (z : ℤ) (d) : cellDartVertex T ((p ^ z) d) = cellDartVertex T d := by
    induction z using Int.induction_on generalizing d with
    | zero => rfl
    | succ z ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hs]
    | pred z ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      exact hsi d
  rw [← hz, hp]

theorem sameCycle_of_endpoint_eq {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    {a b : Fin (2 * (n - 1))} (h : cellDartVertex T a = cellDartVertex T b) :
    (insertedCornerPermutation hn T).SameCycle a b := by
  let p := insertedCornerPermutation hn T
  let w := cellDartVertex T a
  let l := insertedVertexDarts hn T w
  have ha : a ∈ l := (mem_insertedVertexDarts_iff hn T w a).mpr rfl
  have hb : b ∈ l := (mem_insertedVertexDarts_iff hn T w b).mpr h.symm
  have hpow (k : ℕ) : (p ^ k) a = (l.formPerm ^ k) a ∧ (p ^ k) a ∈ l := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hw := (mem_insertedVertexDarts_iff hn T w ((p ^ k) a)).mp ih.2
      have he : p ((p ^ k) a) = l.formPerm ((p ^ k) a) := by
        change insertedCornerSuccessor hn T _ = _
        rw [insertedCornerSuccessor_eq_formPerm, hw]
      rw [he, ← ih.1]
      exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩
  obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hb
  let k := (j + l.length - i) % l.length
  have hmod : (i + k) % l.length = j := by
    dsimp only [k]
    rw [Nat.add_mod_mod, show i + (j + l.length - i) = j + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have he := List.formPerm_pow_apply_getElem l (insertedVertexDarts_nodup hn T w) k i hi
  rw [hai] at he
  have hidx : (⟨(i + k) % l.length, Nat.mod_lt _ (i.zero_le.trans_lt hi)⟩ : Fin l.length) =
      ⟨j, hj⟩ := Fin.ext hmod
  have hget := congrArg l.get hidx
  exact ⟨k, by rw [zpow_natCast]; exact (hpow k).1.trans (he.trans (hget.trans hbj))⟩

def insertedOrbitEquiv {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    OrbitClass (insertedCornerPermutation hn T) ≃ Option (LeafVertex T.1.tree) := by
  let f : OrbitClass (insertedCornerPermutation hn T) → Option (LeafVertex T.1.tree) :=
    Quotient.lift (cellDartVertex T) (fun _ _ h => endpoint_eq_of_sameCycle hn T h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound (sameCycle_of_endpoint_eq hn T h)
  · intro w
    cases w with
    | none =>
      obtain ⟨d, hd⟩ := point_has_target hn T
      exact ⟨orbit (insertedCornerPermutation hn T) d, hd⟩
    | some u =>
      obtain ⟨i, hi⟩ := endpoint_has_source hn T u
      exact ⟨orbit (insertedCornerPermutation hn T) (sourceDart i), hi⟩

theorem bdgjsRawRotation_bipartite {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) :
    ∃ c : Fin (2 * (n - 1)) → Bool,
      (∀ d, c (pairedDartPerm (n - 1) d) = !c d) ∧
      ∀ d, c (insertedCornerPermutation hn T d) = c d := by
  let c (d) := decide (endpointLabel T.1 (cellDartVertex T d) % 2 = 0)
  refine ⟨c, ?_, ?_⟩
  · intro d
    obtain ⟨i, rfl | rfl⟩ := source_or_target d
    · rw [paired_source]
      exact parity_flip _ _ (endpointLabel_dartStep hn T i)
    · rw [paired_target]
      have hp : c (targetDart i) = !c (sourceDart i) :=
        parity_flip _ _ (endpointLabel_dartStep hn T i)
      rw [hp, Bool.not_not]
  · intro d
    change decide (endpointLabel T.1
      (cellDartVertex T (insertedCornerSuccessor hn T d)) % 2 = 0) = c d
    rw [insertedCornerSuccessor_preserves]


def RotationWord {D : Type*} (α σ : Equiv.Perm D) (a b : D) : Prop :=
  ∃ w : List (Equiv.Perm D),
    (∀ g ∈ w, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
    w.foldl (fun d g => g d) a = b

theorem rotationWord_trans {D : Type*} {α σ : Equiv.Perm D} {a b c : D}
    (hab : RotationWord α σ a b) (hbc : RotationWord α σ b c) :
    RotationWord α σ a c := by
  obtain ⟨u, hu, hbu⟩ := hab
  obtain ⟨v, hv, hcv⟩ := hbc
  refine ⟨u ++ v, ?_, by rwa [List.foldl_append, hbu]⟩
  intro g hg
  exact (List.mem_append.mp hg).elim (hu g) (hv g)

theorem rotationWord_symm {D : Type*} {α σ : Equiv.Perm D} {a b : D}
    (hab : RotationWord α σ a b) : RotationWord α σ b a := by
  obtain ⟨u, hu, rfl⟩ := hab
  induction u generalizing a with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g u ih =>
    have h := ih (a := g a) (fun k hk => hu k (List.mem_cons_of_mem g hk))
    apply rotationWord_trans h
    refine ⟨[g.symm], ?_, by simp⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    rcases hu g List.mem_cons_self with rfl | rfl | rfl | rfl <;> simp

theorem rotationWord_of_sameCycle {D : Type*} [Finite D] {α σ : Equiv.Perm D}
    {a b : D} (h : σ.SameCycle a b) : RotationWord α σ a b := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    apply rotationWord_trans ih
    exact ⟨[σ], by simp, rfl⟩

theorem bdgjsRawRotation_connected {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) :
    RotationConnected (pairedDartPerm (n - 1))
      (insertedCornerPermutation hn T) := by
  let α := pairedDartPerm (n - 1)
  let σ := insertedCornerPermutation hn T
  let endpoint := cellDartVertex T
  let z (d) := endpointLabel T.1 (endpoint d)
  let rank (d) := (z d - (minLabel T.1 - 1)).toNat
  obtain ⟨p, hp⟩ := point_has_target hn T
  have hnonneg (d) : 0 ≤ z d - (minLabel T.1 - 1) := by
    change 0 ≤ endpointLabel T.1 (endpoint d) - (minLabel T.1 - 1)
    cases he : endpoint d with
    | none => simp [endpointLabel]
    | some u =>
      rw [endpointLabel]
      have hmin : minLabel T.1 ≤ T.1.label u.1 :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩)
      omega
  have hdec (i) : rank (targetDart i) < rank (sourceDart i) := by
    have hd := endpointLabel_dartStep hn T i
    change z (sourceDart i) = z (targetDart i) + 1 at hd
    have ha := Int.toNat_of_nonneg (hnonneg (sourceDart i))
    have hb := Int.toNat_of_nonneg (hnonneg (targetDart i))
    change (rank (sourceDart i) : ℤ) = z (sourceDart i) - (minLabel T.1 - 1) at ha
    change (rank (targetDart i) : ℤ) = z (targetDart i) - (minLabel T.1 - 1) at hb
    omega
  have hcycle (a b) (h : endpoint a = endpoint b) : RotationWord α σ a b :=
    rotationWord_of_sameCycle (sameCycle_of_endpoint_eq hn T h)
  have hreach (k : ℕ) : ∀ d, rank d = k → RotationWord α σ d p := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro d hk
      cases he : endpoint d with
      | none => exact hcycle d p (he.trans hp.symm)
      | some u =>
        obtain ⟨i, hi⟩ := endpoint_has_source hn T u
        have hr (d e) (h : endpoint d = endpoint e) : rank d = rank e := by
          dsimp only [rank, z]
          rw [h]
        have hless := hdec i
        rw [← hr d (sourceDart i) (he.trans hi.symm), hk] at hless
        refine rotationWord_trans (hcycle d (sourceDart i) (he.trans hi.symm)) ?_
        refine rotationWord_trans ?_ (ih _ hless _ rfl)
        exact ⟨[α], by simp, paired_source i⟩
  intro a b
  exact rotationWord_trans (hreach _ a rfl) (rotationWord_symm (hreach _ b rfl))

theorem face_has_targetDart {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    Function.Surjective (fun i : Fin (n - 1) =>
      orbit ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
        (targetDart i)) := by
  let α := pairedDartPerm (n - 1)
  let σ := insertedCornerPermutation hn T
  let p := α.trans σ
  let z (d) := endpointLabel T.1 (cellDartVertex T d)
  intro f
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  change orbit p d = f at hd
  by_contra h
  have hs (k : ℕ) : ∃ i, (p ^ k) d = sourceDart i := by
    obtain ⟨i, hi | hi⟩ := source_or_target ((p ^ k) d)
    · exact ⟨i, hi⟩
    · have horbit : orbit p ((p ^ k) d) = orbit p d :=
        Quotient.sound ((Equiv.Perm.SameCycle.refl p d).pow_left (n := k))
      exfalso
      apply h
      refine ⟨i, ?_⟩
      change orbit p (targetDart i) = f
      rw [← hi]
      exact horbit.trans hd
  have hp (k : ℕ) : z ((p ^ k) d) = z d - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨i, hi⟩ := hs k
      have hstep := endpointLabel_dartStep hn T i
      change z (sourceDart i) = z (targetDart i) + 1 at hstep
      rw [hi] at ih ⊢
      change z (σ (α (sourceDart i))) = _
      rw [show α (sourceDart i) = targetDart i from paired_source i]
      have hz : z (σ (targetDart i)) = z (targetDart i) :=
        congrArg (endpointLabel T.1) (insertedCornerSuccessor_preserves hn T _)
      rw [hz]
      omega
  have hr := hp (orderOf p)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hr
  have hpos := orderOf_pos p
  omega

abbrev ExpandedBlackVertex (t : PlaneTree) := {u : t.Vertex // ¬ Even u.1.length}

theorem blackCorner_bound {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    2 * j.1 + 1 < (jsExpandEven T.1.tree).vertexContour.length := by
  rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hj := j.2
  omega

def expandedBlackCorner {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    ExpandedBlackVertex (jsExpandEven T.1.tree) := by
  let t := jsExpandEven T.1.tree
  let a := t.vertexContour[2 * j.1 + 1]'(blackCorner_bound T j)
  refine ⟨⟨a, (mem_vertexContour_iff _ _).mp (List.getElem_mem _)⟩, ?_⟩
  have h := vertexContour_parity t (2 * j.1 + 1) (blackCorner_bound T j)
  change ¬ Even a.length
  rw [Nat.even_iff]
  change a.length % 2 = (2 * j.1 + 1) % 2 at h
  omega

theorem expandedBlackCorner_surjective {n K : ℕ} (T : LabelledMobileCell n K) :
    Function.Surjective (expandedBlackCorner T) := by
  intro u
  let t := jsExpandEven T.1.tree
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((mem_vertexContour_iff t u.1.1).mpr u.1.2)
  have h := vertexContour_parity t j hj
  rw [he] at h
  have hu := u.2
  rw [Nat.even_iff] at hu
  have hlen : t.vertexContour.length = 2 * (n - 1) + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  rw [hlen] at hj
  have hid : 2 * (j / 2) + 1 = j := by omega
  let i : Fin (n - 1) := ⟨j / 2, by omega⟩
  refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
  have hc : (⟨2 * i.1 + 1, blackCorner_bound T i⟩ : Fin t.vertexContour.length) =
      ⟨j, by simpa only [hlen] using hj⟩ := Fin.ext hid
  exact (congrArg t.vertexContour.get hc).trans he

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxFaces.
/-!
# Face walks through the inserted corner darts

The order within a corner block is retained when a white vertex joins its corners.
The first positive return to the target darts determines the face orbits.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

theorem cyclicListSuccessor_split {D : ℕ} (as bs : List (Fin D)) (d e : Fin D)
    (hn : d ∉ as) : cyclicListSuccessor (as ++ d :: e :: bs) d = e := by
  unfold cyclicListSuccessor
  have h (a) (ha : a ∈ as) : a != d := bne_iff_ne.mpr (fun he => hn (he ▸ ha))
  rw [List.dropWhile_append_of_pos h]
  simp

theorem insertedVertexDarts_has_block {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    ∃ as bs, insertedVertexDarts hn T (some (whiteContourLeaf T.1 (cellSource T j))) =
      as ++ cornerDarts T j ++ bs := by
  classical
  obtain ⟨as, bs, h, _⟩ := List.eq_append_cons_of_mem (List.mem_finRange j)
  let keep (d) := decide (cellDartVertex T d =
    some (whiteContourLeaf T.1 (cellSource T j)))
  refine ⟨(as.flatMap (cornerDarts T)).filter keep, (bs.flatMap (cornerDarts T)).filter keep, ?_⟩
  change (((List.finRange (n - 1)).flatMap (cornerDarts T)).filter keep) = _
  have hkeep : ((cornerDarts T j).filter keep) = cornerDarts T j := by
    apply List.filter_eq_self.mpr
    intro d hd
    have hc := (mem_cornerDarts_iff T j d).mp hd
    simp [keep, cellDartVertex, hc]
  rw [h]
  simp only [List.flatMap_append, List.flatMap_cons, List.filter_append, hkeep, List.append_assoc]

theorem insertedCornerPermutation_withinCorner {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) (h : cellSuccessor T i = some j) :
    insertedCornerPermutation hn T (targetDart i) =
      cyclicListSuccessor (cornerDarts T j) (targetDart i) := by
  let d := targetDart i
  have hc : cellCorner T d = some j := (cellCorner_target T i).trans h
  have hd : cellDartVertex T d = some (whiteContourLeaf T.1 (cellSource T j)) := by
    simp [cellDartVertex, hc]
  have hm : d ∈ cornerDarts T j := (mem_cornerDarts_iff T j d).mpr hc
  obtain ⟨xs, ys, ht, h1⟩ := List.eq_append_cons_of_mem hm
  have hy : ys ≠ [] := by
    intro hy
    have hl : (cornerDarts T j).getLast? = some (sourceDart j) := by
      unfold cornerDarts
      simp
    rw [ht, hy] at hl
    have he : targetDart i = sourceDart j := Option.some.inj (by simpa using hl)
    exact targetDart_ne_sourceDart i j he
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hy
  obtain ⟨as, bs, he⟩ := insertedVertexDarts_has_block hn T j
  have hwhole : insertedVertexDarts hn T (some (whiteContourLeaf T.1 (cellSource T j))) =
      (as ++ xs) ++ (d :: x :: (xs' ++ bs)) := by
    rw [he, ht]
    simp only [List.append_assoc, List.cons_append]
  have h2 : d ∉ as ++ xs := by
    have hn := insertedVertexDarts_nodup hn T
      (some (whiteContourLeaf T.1 (cellSource T j)))
    rw [hwhole] at hn
    exact fun hd => hn.disjoint hd List.mem_cons_self
  change cyclicListSuccessor (insertedVertexDarts hn T (cellDartVertex T d)) d = _
  rw [hd, hwhole, ht, cyclicListSuccessor_split _ _ _ _ h1,
    cyclicListSuccessor_split _ _ _ _ h2]

def whiteVisitCorners {n K : ℕ} (T : LabelledMobileCell n K)
    (u : LeafVertex T.1.tree) : List (Fin (n - 1)) := by
  classical
  exact (List.finRange (n - 1)).filter fun j =>
    decide (whiteContourLeaf T.1 (cellSource T j) = u)

def nextWhiteVisit {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : Fin (n - 1) :=
  (whiteVisitCorners T (whiteContourLeaf T.1 (cellSource T i))).formPerm i

def previousBlackVisit {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) : Fin (n - 1) :=
  (finRotate (n - 1)).symm (nextWhiteVisit T i)

theorem insertedVertexDarts_flatMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (u : LeafVertex T.1.tree) :
    insertedVertexDarts hn T (some u) = (whiteVisitCorners T u).flatMap (cornerDarts T) := by
  classical
  let keep (d : Fin (2 * (n - 1))) := decide (cellDartVertex T d = some u)
  let keepCorner (j : Fin (n - 1)) := decide (whiteContourLeaf T.1 (cellSource T j) = u)
  have hkeep (j) (d) (hd : d ∈ cornerDarts T j) : keep d = keepCorner j := by
    have hc := (mem_cornerDarts_iff T j d).mp hd
    simp [keep, keepCorner, cellDartVertex, hc]
  change ((List.finRange (n - 1)).flatMap (cornerDarts T)).filter keep =
    ((List.finRange (n - 1)).filter keepCorner).flatMap (cornerDarts T)
  generalize List.finRange (n - 1) = cs
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    simp only [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    cases he : keepCorner j with
    | false =>
      have hnil : (cornerDarts T j).filter keep = [] := List.filter_eq_nil_iff.mpr
        (fun d hd => by rw [hkeep j d hd, he]; decide)
      rw [hnil]
      rfl
    | true =>
      have hall : (cornerDarts T j).filter keep = cornerDarts T j := List.filter_eq_self.mpr
        (fun d hd => (hkeep j d hd).trans he)
      rw [hall]
      rfl

def cornerHead {n K : ℕ} (T : LabelledMobileCell n K) (j : Fin (n - 1)) :
    Fin (2 * (n - 1)) :=
  (cornerDarts T j).head?.getD (sourceDart j)

theorem precedingCorner_zero {N : ℕ} (j : Fin N) :
    precedingCorner j ⟨0, j.pos⟩ = (finRotate N).symm j := by
  let _ := j.neZero
  by_cases h : N = 1
  · apply Fin.ext
    have h₁ := (precedingCorner j ⟨0, j.pos⟩).2
    have h₂ := ((finRotate N).symm j).2
    omega
  · have hN : 1 < N := by have := j.pos; omega
    rw [finRotate_symm_apply]
    apply Fin.ext
    change (j.1 + N - 1 - 0) % N = (j - 1).1
    rw [Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt hN, Nat.sub_zero]
    congr 1
    omega

theorem cornerHead_of_predecessor {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (hj : cellSuccessor T ((finRotate (n - 1)).symm j) = some j) :
    cornerHead T j = targetDart ((finRotate (n - 1)).symm j) := by
  have hhead : (List.finRange (n - 1)).head? = some ⟨0, j.pos⟩ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
      (show 0 < (List.finRange (n - 1)).length by simpa only [List.length_finRange] using j.pos),
      List.getElem_finRange]
    rfl
  obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.mp hhead
  unfold cornerHead
  rw [cornerDarts_eq, hc, List.map_cons, precedingCorner_zero, List.filter_cons_of_pos]
  · rfl
  · exact beq_iff_eq.mpr hj

theorem head_flatMap_cornerDarts {n K : ℕ} (T : LabelledMobileCell n K)
    (js : List (Fin (n - 1))) :
    (js.flatMap (cornerDarts T)).head? = js.head?.map (cornerHead T) := by
  cases js with
  | nil => rfl
  | cons j js =>
    have hne : cornerDarts T j ≠ [] := by simp [cornerDarts]
    obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil hne
    simp [List.flatMap_cons, cornerHead, he]

theorem cyclicListSuccessor_endBlock {D : ℕ} (as bs : List (Fin D)) (d : Fin D)
    (hd : d ∉ as) :
    cyclicListSuccessor (as ++ d :: bs) d =
      bs.head?.getD ((as ++ d :: bs).head?.getD d) := by
  unfold cyclicListSuccessor
  have h (a) (ha : a ∈ as) : a != d := bne_iff_ne.mpr (fun he => hd (he ▸ ha))
  rw [List.dropWhile_append_of_pos h]
  cases bs <;> simp

theorem insertedCornerPermutation_source {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    insertedCornerPermutation hn T (sourceDart i) = cornerHead T (nextWhiteVisit T i) := by
  classical
  let u := whiteContourLeaf T.1 (cellSource T i)
  let l := whiteVisitCorners T u
  have hi : i ∈ l := by simp [l, u, whiteVisitCorners]
  have hl : l.Nodup := (List.nodup_finRange _).filter _
  obtain ⟨as, bs, h, ha⟩ := List.eq_append_cons_of_mem hi
  let before := ((List.finRange (n - 1)).map (precedingCorner i)).filter
    (fun j => cellSuccessor T j == some i) |>.map targetDart
  have hc : cornerDarts T i = before ++ [sourceDart i] := cornerDarts_eq T i
  let pre := as.flatMap (cornerDarts T) ++ before
  let post := bs.flatMap (cornerDarts T)
  have hwhole : l.flatMap (cornerDarts T) = pre ++ sourceDart i :: post := by
    rw [h, List.flatMap_append, List.flatMap_cons, hc]
    simp [pre, post, List.append_assoc]
  have hn' : sourceDart i ∉ pre := by
    have hnd := insertedVertexDarts_nodup hn T (some u)
    rw [insertedVertexDarts_flatMap] at hnd
    change (l.flatMap (cornerDarts T)).Nodup at hnd
    rw [hwhole] at hnd
    exact fun hp => hnd.disjoint hp List.mem_cons_self
  have hv : cellDartVertex T (sourceDart i) = some u := by
    rw [cellDartVertex, cellCorner_source]
    rfl
  have hnext : nextWhiteVisit T i = bs.head?.getD (l.head?.getD i) := by
    change l.formPerm i = _
    rw [← cyclicListSuccessor_eq_formPerm l hl i hi, h, cyclicListSuccessor_endBlock _ _ _ ha]
  change cyclicListSuccessor (insertedVertexDarts hn T (cellDartVertex T (sourceDart i)))
    (sourceDart i) = _
  rw [hv, insertedVertexDarts_flatMap]
  change cyclicListSuccessor (l.flatMap (cornerDarts T)) (sourceDart i) = _
  rw [hwhole, cyclicListSuccessor_endBlock _ _ _ hn', ← hwhole, head_flatMap_cornerDarts, hnext]
  simp only [head_flatMap_cornerDarts]
  have hhead : l.head? ≠ none := fun he =>
    List.ne_nil_of_mem hi (List.head?_eq_none_iff.mp he)
  cases hb : bs.head? with
  | some b => rfl
  | none =>
    cases hlh : l.head? with
    | some a => rfl
    | none => exact (hhead hlh).elim

theorem firstReturn_of_contourGap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    {q : Equiv.Perm (Fin (2 * (n - 1)))}
    (hq : q = (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
    (hgap : ∀ j, cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j →
      ∃ k : ℕ, (q ^ k) (cornerHead T j) = targetDart ((finRotate (n - 1)).symm j) ∧
        ∀ l : ℕ, l < k → ∀ i, (q ^ l) (cornerHead T j) ≠ targetDart i)
    (i : Fin (n - 1)) :
    ∃ k : ℕ, 0 < k ∧ (q ^ k) (targetDart i) = targetDart (previousBlackVisit T i) ∧
      ∀ l : ℕ, 0 < l → l < k → ∀ j, (q ^ l) (targetDart i) ≠ targetDart j := by
  have hs : q (targetDart i) = cornerHead T (nextWhiteVisit T i) := by
    rw [hq, Equiv.trans_apply, paired_target, insertedCornerPermutation_source]
  let j := nextWhiteVisit T i
  by_cases hj : cellSuccessor T ((finRotate (n - 1)).symm j) = some j
  · refine ⟨1, Nat.one_pos, ?_, fun l hpos hlt => (by omega : False).elim⟩
    rw [pow_one, hs]
    exact cornerHead_of_predecessor T j hj
  obtain ⟨k, hk, hl⟩ := hgap j hj
  refine ⟨k + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [pow_succ, Equiv.Perm.mul_apply, hs]
    exact hk
  · intro l hpos hlt j he
    have hev : l = l - 1 + 1 := by omega
    rw [hev, pow_succ, Equiv.Perm.mul_apply, hs] at he
    exact hl (l - 1) (by omega) j he

theorem face_orbit_iff_iterate_of_firstReturn {N : ℕ}
    (q : Equiv.Perm (Fin (2 * N))) (next : Fin N → Fin N)
    (hnext : ∀ i, ∃ k : ℕ, 0 < k ∧ (q ^ k) (targetDart i) = targetDart (next i) ∧
      ∀ l : ℕ, 0 < l → l < k → ∀ j, (q ^ l) (targetDart i) ≠ targetDart j)
    (i j : Fin N) :
    orbit q (targetDart i) = orbit q (targetDart j) ↔ ∃ k : ℕ, next^[k] i = j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Quotient.eq.mp h).exists_nat_pow_eq
    clear h
    revert i j
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i j hk
      by_cases hz : k = 0
      · subst k
        simp only [pow_zero, Equiv.Perm.one_apply] at hk
        exact ⟨0, targetDart_injective _ hk⟩
      · obtain ⟨r, hr, he, hx⟩ := hnext i
        have hle : r ≤ k := by
          by_contra! hle
          exact hx k (Nat.pos_of_ne_zero hz) hle j hk
        have hrest : (q ^ (k - r)) (targetDart (next i)) = targetDart j := by
          rw [← he, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
          exact hk
        obtain ⟨l, hl⟩ := ih (k - r) (by omega) (next i) j hrest
        exact ⟨l + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨k, rfl⟩
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      obtain ⟨r, _, hr, _⟩ := hnext i
      have h : q.SameCycle (targetDart i) (targetDart (next i)) := by
        exact ⟨r, by rw [zpow_natCast]; exact hr⟩
      rw [Function.iterate_succ_apply]
      exact (Quotient.sound h).trans (ih (next i))

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxGap.
/-!
# Successor arcs in a contour interval

A cyclic coordinate starting at a given corner lets us express the first label descent
and the order of the incoming darts in the target wedge.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def contourAdvance {N : ℕ} (j : Fin N) (k : ℕ) : Fin N :=
  ⟨(j.1 + k) % N, Nat.mod_lt _ j.pos⟩

theorem contourAdvance_zero {N : ℕ} (j : Fin N) : contourAdvance j 0 = j :=
  Fin.ext (by simp [contourAdvance, Nat.mod_eq_of_lt j.2])

theorem contourAdvance_add {N : ℕ} (j : Fin N) (a b : ℕ) :
    contourAdvance (contourAdvance j a) b = contourAdvance j (a + b) :=
  Fin.ext (by simp [contourAdvance, Nat.add_assoc])

theorem contourAdvance_period {N : ℕ} (j : Fin N) (a : ℕ) :
    contourAdvance j (a + N) = contourAdvance j a :=
  Fin.ext (by simp [contourAdvance, ← Nat.add_assoc])

theorem contourAdvance_full {N : ℕ} (j : Fin N) : contourAdvance j N = j := by
  simpa only [Nat.zero_add] using (contourAdvance_period j 0).trans (contourAdvance_zero j)

def contourOffset {N : ℕ} (j i : Fin N) : ℕ := (i.1 + N - j.1) % N

theorem contourOffset_lt {N : ℕ} (j i : Fin N) : contourOffset j i < N :=
  Nat.mod_lt _ j.pos

theorem contourAdvance_offset {N : ℕ} (j i : Fin N) :
    contourAdvance j (contourOffset j i) = i := by
  apply Fin.ext
  change (j.1 + (i.1 + N - j.1) % N) % N = i.1
  rw [Nat.add_mod_mod, show j.1 + (i.1 + N - j.1) = i.1 + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem contourOffset_advance {N : ℕ} (j : Fin N) (k : ℕ) :
    contourOffset j (contourAdvance j k) = k % N := by
  change ((j.1 + k) % N + N - j.1) % N = k % N
  have hj := j.2
  have hh := Nat.mod_lt (j.1 + k) j.pos
  have hcancel : (j.1 + k) % N + N - j.1 + j.1 = (j.1 + k) % N + N := by omega
  apply Nat.ModEq.add_right_cancel' j.1
  rw [hcancel, Nat.add_comm k j.1]
  exact (Nat.mod_modEq _ _).add_right N |>.trans (by simp [Nat.ModEq])

theorem contourAdvance_inj {N : ℕ} (j : Fin N) {a b : ℕ}
    (ha : a < N) (hb : b < N) (h : contourAdvance j a = contourAdvance j b) : a = b := by
  have he := congrArg (contourOffset j) h
  simpa only [contourOffset_advance, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he

theorem contourAdvance_pred {N : ℕ} (j : Fin N) :
    contourAdvance j (N - 1) = (finRotate N).symm j := by
  rw [← precedingCorner_zero j]
  apply Fin.ext
  change (j.1 + (N - 1)) % N = (j.1 + N - 1 - 0) % N
  congr 1
  have := j.pos
  omega

def cellContourLabel {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) : ℤ :=
  whiteContourLabel T.1 (cellSource T i)

theorem cellContourLabel_step {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (k : ℕ) :
    cellContourLabel T (contourAdvance j (k + 1)) ≥
      cellContourLabel T (contourAdvance j k) - 1 := by
  let i := contourAdvance j k
  have hc : cellSource T (contourAdvance i 1) = contourAdvance (cellSource T i) 1 := by
    apply Fin.ext
    change (i.1 + 1) % (n - 1) = (i.1 + 1) % (T.1.tree.size - 1)
    rw [T.2.1]
  rw [← contourAdvance_add]
  change whiteContourLabel T.1 (cellSource T (contourAdvance i 1)) ≥
    whiteContourLabel T.1 (cellSource T i) - 1
  rw [hc]
  exact whiteContourLabel_cyclic_step T.1 (cellSource T i)

theorem cellSuccessor_none {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    cellSuccessor T i = none ↔ cellContourLabel T i = minLabel T.1 := by
  rw [cellSuccessor, Option.map_eq_none_iff]
  exact bdgjsSuccessor_none_iff T.1 (cellSource T i)

theorem cellContourLabel_min {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    minLabel T.1 ≤ cellContourLabel T i := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(whiteContourLeaf T.1 (cellSource T i)).1, Finset.mem_univ _, rfl⟩

theorem cellSuccessor_some_iff {n K : ℕ} (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) : cellSuccessor T i = some j ↔
    cellContourLabel T j = cellContourLabel T i - 1 ∧
      ∃ k, 0 < k ∧ k < n - 1 ∧ contourAdvance i k = j ∧
        ∀ l, 0 < l → l < k →
          cellContourLabel T (contourAdvance i l) ≠ cellContourLabel T i - 1 := by
  let p (u : Fin (T.1.tree.size - 1)) := decide (whiteContourLabel T.1 u = cellContourLabel T i - 1)
  let l := cyclicWhiteContour T.1 (cellSource T i)
  have hl : l.length = n - 1 := by simp [l, cyclicWhiteContour, T.2.1]
  have hc (k : ℕ) (hk : k < l.length) :
      l[k] = cellSource T (contourAdvance i (k + 1)) := by
    apply Fin.ext
    simp only [l, cyclicWhiteContour, List.getElem_map, List.getElem_range, cellSource,
      Fin.val_cast, contourAdvance]
    rw [T.2.1, Nat.add_right_comm, Nat.add_assoc]
  have hmap (a : Option (Fin (T.1.tree.size - 1))) :
      a.map (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1)) = some j ↔
        a = some (cellSource T j) := by
    cases a with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      constructor <;> intro h <;> apply Fin.ext
      · have e := congrArg Fin.val h
        exact e
      · have e := congrArg Fin.val h
        exact e
  have hs : cellSuccessor T i = some j ↔
      cellContourLabel T i ≠ minLabel T.1 ∧ l.find? p = some (cellSource T j) := by
    rw [cellSuccessor, hmap, bdgjsSuccessor]
    change (if cellContourLabel T i = minLabel T.1 then none else l.find? p) = _ ↔ _
    split <;> simp_all
  rw [hs, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨_, hj, a, ha, he, hmin⟩
    have heq : contourAdvance i (a + 1) = j := by
      have e := congrArg Fin.val ((hc a ha).symm.trans he)
      exact Fin.ext e
    have hp : cellContourLabel T j = cellContourLabel T i - 1 := of_decide_eq_true hj
    have hlt : a + 1 < n - 1 := by
      by_contra! hn
      have heN : a + 1 = n - 1 := by omega
      rw [heN, contourAdvance_full] at heq
      subst j
      omega
    refine ⟨hp, a + 1, by omega, hlt, heq, fun b hb hab h => ?_⟩
    have hn := hmin (b - 1) (by omega)
    rw [hc, show b - 1 + 1 = b by omega] at hn
    have ht : p (cellSource T (contourAdvance i b)) = true := decide_eq_true h
    rw [ht] at hn
    cases hn
  · rintro ⟨hj, a, ha, haN, rfl, hmin⟩
    refine ⟨?_, decide_eq_true hj, a - 1, by omega, ?_, ?_⟩
    · have h := cellContourLabel_min T (contourAdvance i a)
      omega
    · rw [hc, show a - 1 + 1 = a by omega]
    · intro b hb
      rw [hc]
      have hn : ¬ p (cellSource T (contourAdvance i (b + 1))) = true := by
        intro ht
        exact hmin (b + 1) (by omega) (by omega) (of_decide_eq_true ht)
      rw [Bool.eq_false_iff.mpr hn]
      rfl

theorem first_weakly_lower_label (z : ℕ → ℤ)
    (hstep : ∀ k, z (k + 1) ≥ z k - 1) {a b : ℕ} {h : ℤ}
    (ha : z a > h) (hab : a < b) (hb : z b ≤ h) :
    ∃ r, a < r ∧ r ≤ b ∧ z r = h ∧ ∀ k, a ≤ k → k < r → h < z k := by
  let hex : ∃ r, a < r ∧ z r ≤ h := ⟨b, hab, hb⟩
  let r := Nat.find hex
  have hr : a < r ∧ z r ≤ h := Nat.find_spec hex
  have hmin (k : ℕ) (hak : a ≤ k) (hkr : k < r) : h < z k := by
    rcases eq_or_lt_of_le hak with rfl | hak
    · exact ha
    · by_contra! hle
      exact (Nat.find_min hex hkr) ⟨hak, hle⟩
  have hprev := hmin (r - 1) (by omega) (by omega)
  have hs := hstep (r - 1)
  rw [show r - 1 + 1 = r by omega] at hs
  exact ⟨r, hr.1, Nat.find_min' hex ⟨hab, hb⟩, by omega, hmin⟩

theorem cellSuccessor_of_firstDrop {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) {a b : ℕ} (hab : a < b) (hb : b ≤ a + (n - 1) - 1)
    (he : cellContourLabel T (contourAdvance j b) =
      cellContourLabel T (contourAdvance j a) - 1)
    (hbefore : ∀ c, a < c → c < b → cellContourLabel T (contourAdvance j c) ≠
      cellContourLabel T (contourAdvance j a) - 1) :
    cellSuccessor T (contourAdvance j a) = some (contourAdvance j b) := by
  apply (cellSuccessor_some_iff T _ _).mpr
  refine ⟨he, b - a, by omega, by omega, ?_, ?_⟩
  · rw [contourAdvance_add, Nat.add_sub_of_le hab.le]
  · intro d hd hdb
    rw [contourAdvance_add]
    exact hbefore (a + d) (by omega) (by omega)

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxGapWalk.
/-!
# The face walk across a contour gap

The walk follows successive label descents until it reaches the label at the corner
immediately before the gap. It then returns to the target dart of that corner.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def reverseCornerScan {N : ℕ} (j : Fin N) : List (Fin N) :=
  (List.finRange N).map (precedingCorner j)

theorem length_reverseCornerScan {N : ℕ} (j : Fin N) :
    (reverseCornerScan j).length = N := by simp [reverseCornerScan]

theorem getElem_reverseCornerScan {N : ℕ} (j : Fin N) (k : ℕ)
    (hk : k < (reverseCornerScan j).length) :
    (reverseCornerScan j)[k] = contourAdvance j (N - 1 - k) := by
  have hkN : k < N := by simpa only [length_reverseCornerScan] using hk
  apply Fin.ext
  simp only [reverseCornerScan, List.getElem_map, List.getElem_finRange, precedingCorner,
    contourAdvance, Fin.val_cast]
  congr 1
  omega

theorem reverseCornerScan_rotated {N : ℕ} (j : Fin N) :
    reverseCornerScan j = ((List.finRange N).rotate j.1).reverse := by
  apply List.ext_getElem (by simp [length_reverseCornerScan])
  intro k hk hk'
  rw [getElem_reverseCornerScan, List.getElem_reverse, List.getElem_rotate, List.getElem_finRange]
  apply Fin.ext
  simp only [List.length_rotate, List.length_finRange, contourAdvance, Fin.val_cast]
  rw [Nat.add_comm j.1]

theorem getElem_reverseCornerScan_advance {N : ℕ} (j : Fin N)
    (b k : ℕ) (hk : k < (reverseCornerScan (contourAdvance j b)).length) :
    (reverseCornerScan (contourAdvance j b))[k] =
      contourAdvance j (if k < b then b - 1 - k else b + (N - 1 - k)) := by
  have hkN : k < N := by simpa only [length_reverseCornerScan] using hk
  rw [getElem_reverseCornerScan, contourAdvance_add]
  split
  · rw [show b + (N - 1 - k) = (b - 1 - k) + N by omega, contourAdvance_period]
  · rfl

theorem filtered_suffix_at {α : Type*} (l : List α) (p : α → Bool)
    (r : ℕ) (hr : r < l.length) (hp : p l[r] = true) :
    l.filter p = (l.take r).filter p ++ l[r] :: (l.drop (r + 1)).filter p := by
  conv_lhs =>
    rw [← List.take_append_drop r l, ← List.getElem_cons_drop hr, List.filter_append,
      List.filter_cons_of_pos hp]

theorem filtered_drop_eq_nil {α : Type*} (l : List α) (p : α → Bool) (r : ℕ)
    (h : ∀ k (hk : k < l.length), r ≤ k → p l[k] = false) :
    (l.drop r).filter p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hx
  exact Bool.eq_false_iff.mp (h (r + k) (by omega) (by omega))

theorem filtered_drop_starts_at {α : Type*} (l : List α) (p : α → Bool) (r s : ℕ)
    (hrs : r ≤ s) (hs : s < l.length) (hp : p l[s] = true)
    (h : ∀ k (hk : k < l.length), r ≤ k → k < s → p l[k] = false) :
    (l.drop r).filter p = l[s] :: (l.drop (s + 1)).filter p := by
  have hidx : s - r < (l.drop r).length := by simp only [List.length_drop]; omega
  have helem : (l.drop r)[s - r] = l[s] := by
    simp only [List.getElem_drop, Nat.add_sub_of_le hrs]
  have hsplit := filtered_suffix_at (l.drop r) p (s - r) hidx (by rwa [helem])
  rw [hsplit]
  have hnil : (((l.drop r).take (s - r)).filter p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hx
    rw [List.getElem_drop]
    simp only [List.length_drop] at hk
    exact Bool.eq_false_iff.mp (h (r + k) (by omega) (by omega) (by omega))
  rw [hnil, List.nil_append, helem, List.drop_drop,
    show r + (s - r + 1) = s + 1 by omega]

theorem q_source_of_cornerSuffix {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (i j : Fin (n - 1))
    (hij : cellSuccessor T i = some j) (xs ys : List (Fin (2 * (n - 1)))) (d : Fin (2 * (n - 1)))
    (hl : cornerDarts T j = xs ++ targetDart i :: d :: ys) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)) (sourceDart i) = d := by
  rw [Equiv.trans_apply, paired_source, insertedCornerPermutation_withinCorner hn T i j hij, hl]
  apply cyclicListSuccessor_split
  intro hm
  have hd := cornerDarts_nodup T j
  rw [hl] at hd
  exact hd.disjoint hm List.mem_cons_self

theorem q_source_lastArc {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a b : ℕ)
    (hab : a < b) (hb : b < n - 1)
    (hi : cellSuccessor T (contourAdvance j a) = some (contourAdvance j b))
    (h : ∀ k, b - 1 - a < k → k < n - 1 →
      cellSuccessor T (contourAdvance j (if k < b then b - 1 - k else b + (n - 1 - 1 - k))) ≠
        some (contourAdvance j b)) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
      (sourceDart (contourAdvance j a)) = sourceDart (contourAdvance j b) := by
  let y := contourAdvance j b
  let l := reverseCornerScan y
  let p (i : Fin (n - 1)) := cellSuccessor T i == some y
  let r := b - 1 - a
  have hr : r < l.length := by rw [length_reverseCornerScan]; dsimp [r]; omega
  have he : l[r] = contourAdvance j a := by
    rw [getElem_reverseCornerScan_advance j]
    rw [ite_eq_left (by dsimp [r]; omega), show b - 1 - r = a by dsimp [r]; omega]
  have hp : p l[r] = true := by rw [he]; exact beq_iff_eq.mpr hi
  have hsuf : (l.drop (r + 1)).filter p = [] := by
    apply filtered_drop_eq_nil
    intro k hk hkr
    dsimp only [p]
    rw [getElem_reverseCornerScan_advance j]
    apply Bool.eq_false_iff.mpr
    have hkN : k < n - 1 := by
      rwa [show l.length = n - 1 from length_reverseCornerScan y] at hk
    exact fun hx => h k (by omega) hkN (beq_iff_eq.mp hx)
  apply q_source_of_cornerSuffix hn T _ y hi (((l.take r).filter p).map targetDart) []
  rw [cornerDarts_eq]
  change ((l.filter p).map targetDart) ++ _ = _
  rw [filtered_suffix_at l p r hr hp, he, hsuf]
  simp [y]

theorem q_source_arcBeforeCut {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a b : ℕ)
    (hab : a < b) (hb : b < n - 1)
    (hi : cellSuccessor T (contourAdvance j a) = some (contourAdvance j b))
    (hj : cellSuccessor T (contourAdvance j (n - 1 - 1)) = some (contourAdvance j b))
    (h : ∀ c, c < a → cellSuccessor T (contourAdvance j c) ≠ some (contourAdvance j b)) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
      (sourceDart (contourAdvance j a)) = targetDart (contourAdvance j (n - 1 - 1)) := by
  let y := contourAdvance j b
  let l := reverseCornerScan y
  let p (i : Fin (n - 1)) := cellSuccessor T i == some y
  let r := b - 1 - a
  have hr : r < l.length := by rw [length_reverseCornerScan]; dsimp [r]; omega
  have hbl : b < l.length := by rwa [length_reverseCornerScan]
  have he : l[r] = contourAdvance j a := by
    rw [getElem_reverseCornerScan_advance j]
    rw [ite_eq_left (by dsimp [r]; omega), show b - 1 - r = a by dsimp [r]; omega]
  have hj' : l[b] = contourAdvance j (n - 1 - 1) := by
    rw [getElem_reverseCornerScan_advance j, ite_eq_right (Nat.lt_irrefl _)]
    congr 1
    omega
  have hp : p l[r] = true := by rw [he]; exact beq_iff_eq.mpr hi
  have hpb : p l[b] = true := by rw [hj']; exact beq_iff_eq.mpr hj
  have hsuf : (l.drop (r + 1)).filter p = l[b] :: (l.drop (b + 1)).filter p := by
    apply filtered_drop_starts_at l p _ _ (by dsimp [r]; omega) hbl hpb
    intro k hk hkr hkb
    dsimp only [p]
    rw [getElem_reverseCornerScan_advance j, ite_eq_left hkb]
    apply Bool.eq_false_iff.mpr
    exact fun hx => h (b - 1 - k) (by dsimp [r] at hkr; omega) (beq_iff_eq.mp hx)
  apply q_source_of_cornerSuffix hn T _ y hi (((l.take r).filter p).map targetDart)
    ((((l.drop (b + 1)).filter p).map targetDart) ++ [sourceDart y])
  rw [cornerDarts_eq]
  change ((l.filter p).map targetDart) ++ _ = _
  rw [filtered_suffix_at l p r hr hp, hsuf, he, hj']
  simp

theorem q_source_pointBeforeCut {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a : ℕ) (ha : a < n - 1)
    (hi : cellSuccessor T (contourAdvance j a) = none)
    (hj : cellSuccessor T (contourAdvance j (n - 1 - 1)) = none)
    (h : ∀ c, c < a → cellSuccessor T (contourAdvance j c) ≠ none) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
      (sourceDart (contourAdvance j a)) = targetDart (contourAdvance j (n - 1 - 1)) := by
  let i := contourAdvance j a
  let l := reverseCornerScan j
  let p (i : Fin (n - 1)) := (cellSuccessor T i).isNone
  let r := n - 1 - 1 - a
  let ds := (l.filter p).map targetDart
  have hr : r < l.length := by rw [length_reverseCornerScan]; dsimp [r]; omega
  have hzero : 0 < l.length := by rw [length_reverseCornerScan]; omega
  have he : l[r] = i := by
    rw [getElem_reverseCornerScan]
    congr 1
    dsimp [r]
    omega
  have hp : p l[r] = true := by simp [p, he, i, hi]
  have hzero' : p l[0] = true := by
    rw [getElem_reverseCornerScan]
    simp [p, hj]
  have hsuf : (l.drop (r + 1)).filter p = [] := by
    apply filtered_drop_eq_nil
    intro k hk hkr
    unfold p
    rw [getElem_reverseCornerScan]
    have hkN : k < n - 1 := by
      rwa [show l.length = n - 1 from length_reverseCornerScan j] at hk
    have hc := h (n - 1 - 1 - k) (by dsimp [r] at hkr; omega)
    cases hval : cellSuccessor T (contourAdvance j (n - 1 - 1 - k)) with
    | none => exact (hc hval).elim
    | some _ => rfl
  have hlast : ds = ((l.take r).filter p).map targetDart ++ [targetDart i] := by
    dsimp only [ds]
    rw [filtered_suffix_at l p r hr hp, he, hsuf]
    simp
  have hhead : ds.head? = some (targetDart (contourAdvance j (n - 1 - 1))) := by
    have hstart := filtered_drop_starts_at l p 0 0 (Nat.le_refl 0) hzero hzero'
      (fun k _ _ hk => (Nat.not_lt_zero k hk).elim)
    rw [List.drop_zero] at hstart
    dsimp only [ds]
    rw [hstart]
    simp only [List.map_cons, List.head?_cons, Option.some.injEq]
    have hz : l[0] = contourAdvance j (n - 1 - 1) := by
      change (reverseCornerScan j)[0] = _
      rw [getElem_reverseCornerScan, Nat.sub_zero]
    rw [hz]
  have hrot : List.IsRotated (insertedVertexDarts hn T none) ds := by
    dsimp only [ds]
    rw [show l = ((List.finRange (n - 1)).rotate j.1).reverse from reverseCornerScan_rotated j,
      List.rotate_eq_drop_append_take (by simp)]
    let as := (List.finRange (n - 1)).take j.1
    let bs := (List.finRange (n - 1)).drop j.1
    have hall : List.finRange (n - 1) = as ++ bs := (List.take_append_drop _ _).symm
    change List.IsRotated (((List.finRange (n - 1)).filter p).reverse.map targetDart)
      (((bs ++ as).reverse.filter p).map targetDart)
    simp only [hall, List.filter_reverse, List.filter_append, List.reverse_append,
      List.map_append]
    exact List.isRotated_append
  have hnd : ds.Nodup := hrot.nodup_iff.mp (insertedVertexDarts_nodup hn T none)
  have hmem : targetDart i ∈ ds := by rw [hlast]; simp
  have hv : cellDartVertex T (targetDart i) = none := by
    rw [cellDartVertex, cellCorner_target, hi]
    rfl
  rw [Equiv.trans_apply, paired_source]
  change insertedCornerSuccessor hn T (targetDart i) = _
  rw [insertedCornerSuccessor_eq_formPerm, hv,
    List.formPerm_eq_of_isRotated (insertedVertexDarts_nodup hn T none) hrot,
    ← cyclicListSuccessor_eq_formPerm _ hnd _ hmem]
  nth_rw 1 [hlast]
  have hnot : targetDart i ∉ ((l.take r).filter p).map targetDart := by
    rw [hlast] at hnd
    exact fun hm => hnd.disjoint hm (List.mem_singleton_self _)
  rw [cyclicListSuccessor_endBlock _ _ _ hnot, ← hlast, hhead]
  rfl

theorem contourGap_head_source {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (h : cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j) :
    cornerHead T j = sourceDart j ∧
      cellContourLabel T (contourAdvance j (n - 1 - 1)) ≤ cellContourLabel T j := by
  let z (k : ℕ) := cellContourLabel T (contourAdvance j k)
  let m := n - 1 - 1
  have hm : m < n - 1 := by have := j.pos; dsimp [m]; omega
  have hz0 : z 0 = cellContourLabel T j := congrArg (cellContourLabel T) (contourAdvance_zero j)
  have hm1 : m + 1 = n - 1 := by dsimp [m]; omega
  have hzN : z (m + 1) = z 0 := by
    change cellContourLabel T (contourAdvance j (m + 1)) =
      cellContourLabel T (contourAdvance j 0)
    rw [hm1, contourAdvance_full, contourAdvance_zero]
  have hz : z m ≤ z 0 := by
    have hs := cellContourLabel_step T j m
    change z (m + 1) ≥ z m - 1 at hs
    rw [hzN] at hs
    by_contra! hlt
    have hmp : 0 < m := by
      by_contra! hzero
      have he : m = 0 := by omega
      rw [he] at hlt
      exact (lt_irrefl _ hlt)
    have hdrop : z (m + 1) = z m - 1 := by omega
    have hsuc := cellSuccessor_of_firstDrop T j (show m < m + 1 by omega)
      (show m + 1 ≤ m + (n - 1) - 1 by omega) hdrop (by omega)
    rw [hm1, contourAdvance_full] at hsuc
    exact h ((contourAdvance_pred j) ▸ hsuc)
  have hin (i : Fin (n - 1)) : cellSuccessor T i ≠ some j := by
    intro hs
    let a := contourOffset j i
    have ha : a < n - 1 := contourOffset_lt j i
    have hai : contourAdvance j a = i := contourAdvance_offset j i
    have hzi := ((cellSuccessor_some_iff T i j).mp hs).1
    have hza : z a = z 0 + 1 := by
      change cellContourLabel T (contourAdvance j a) = z 0 + 1
      rw [hai, hz0]
      omega
    have ham : a < m := by
      by_contra! hge
      have hea : a = m := by dsimp [m] at ha hge ⊢; omega
      rw [hea] at hza
      omega
    obtain ⟨b, hab, hbm, hb, hbefore⟩ := first_weakly_lower_label z
      (cellContourLabel_step T j) (show z a > z 0 by omega) ham hz
    have hs' := cellSuccessor_of_firstDrop T j hab (by dsimp [m] at hbm; omega)
      (show z b = z a - 1 by omega)
      (fun c hac hcb => show z c ≠ z a - 1 by have := hbefore c hac.le hcb; omega)
    rw [hai, hs, Option.some.injEq] at hs'
    have := contourAdvance_inj j (a := 0) (b := b) (Nat.zero_lt_of_lt hm)
      (hbm.trans_lt hm) ((contourAdvance_zero j).trans hs')
    omega
  refine ⟨?_, hz.trans_eq hz0⟩
  have hnil : ((reverseCornerScan j).filter (fun i => cellSuccessor T i == some j)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    exact fun hi => hin i (beq_iff_eq.mp hi)
  rw [cornerHead, cornerDarts_eq]
  change ((((reverseCornerScan j).filter (fun i => cellSuccessor T i == some j)).map targetDart)
    ++ [sourceDart j]).head?.getD _ = _
  rw [hnil]
  rfl

theorem q_source_at_first_label {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a : ℕ) (ha : a < n - 1)
    (hprior : ∀ c, c < a → cellContourLabel T (contourAdvance j a) <
      cellContourLabel T (contourAdvance j c))
    (hle : cellContourLabel T (contourAdvance j (n - 1 - 1)) ≤
      cellContourLabel T (contourAdvance j a)) :
    let z := fun k => cellContourLabel T (contourAdvance j k)
    let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
    if z a = z (n - 1 - 1) then
      q (sourceDart (contourAdvance j a)) = targetDart ((finRotate (n - 1)).symm j)
    else ∃ b, b < n - 1 ∧ z b = z a - 1 ∧ (∀ c, c < b → z b < z c) ∧
      q (sourceDart (contourAdvance j a)) = sourceDart (contourAdvance j b) := by
  let z (k : ℕ) := cellContourLabel T (contourAdvance j k)
  let m := n - 1 - 1
  have hm : m < n - 1 := by dsimp [m]; omega
  have hle' : z m ≤ z a := hle
  change (if z a = z m then _ else _)
  have hzperiod (c : ℕ) : z (c + (n - 1)) = z c := by simp only [z, contourAdvance_period]
  by_cases heq : z a = z m
  · rw [ite_eq_left heq, ← contourAdvance_pred]
    by_cases hbelow : ∃ b, a < b ∧ b ≤ m ∧ z b < z a
    · obtain ⟨b₀, hab₀, hb₀m, hb₀⟩ := hbelow
      obtain ⟨b, hab, hbb₀, hb, hseg⟩ := first_weakly_lower_label z
        (cellContourLabel_step T j) (show z a > z a - 1 by omega) hab₀
        (show z b₀ ≤ z a - 1 by omega)
      have hbm : b < m := by
        have hle : b ≤ m := hbb₀.trans hb₀m
        by_contra! hg
        have he : b = m := by omega
        rw [he] at hb
        omega
      have hblt := hbm.trans hm
      have hs := cellSuccessor_of_firstDrop T j hab (by dsimp [m] at hbm; omega) hb
        (fun c hac hcb => (ne_of_gt (hseg c hac.le hcb)))
      have hex : cellSuccessor T (contourAdvance j m) = some (contourAdvance j b) := by
        have hs' := cellSuccessor_of_firstDrop T j (a := m) (b := b + (n - 1))
          (by dsimp [m]; omega) (by dsimp [m] at hbm ⊢; omega)
          (show z (b + (n - 1)) = z m - 1 by rw [hzperiod]; omega) (by
            intro d hmd hdb
            have hdN : n - 1 ≤ d := by dsimp [m] at hmd; omega
            let c := d - (n - 1)
            have hc : c < b := by dsimp [c]; omega
            have hez : z d = z c := by rw [← hzperiod c]; congr 1; omega
            change z d ≠ z m - 1
            rw [hez, ← heq]
            rcases lt_or_ge c a with hlt | hge
            · have hz := hprior c hlt
              change z a < z c at hz
              omega
            · exact ne_of_gt (hseg c hge hc))
        rwa [contourAdvance_period] at hs'
      apply q_source_arcBeforeCut hn T j a b hab hblt hs hex
      intro c hca hcs
      have hlabel := ((cellSuccessor_some_iff T _ _).mp hcs).1
      change z b = z c - 1 at hlabel
      have hh := hprior c hca
      change z a < z c at hh
      omega
    · have hmin : z a = minLabel T.1 := by
        have hsize : 1 < T.1.tree.size := by rw [T.2.1]; omega
        let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) (minimumSource T.1 hsize)
        let c := contourOffset j i
        have hc := contourOffset_lt j i
        have hzmin : z c = minLabel T.1 := by
          change cellContourLabel T (contourAdvance j (contourOffset j i)) = minLabel T.1
          rw [contourAdvance_offset]
          have e : cellSource T i = minimumSource T.1 hsize := Fin.ext rfl
          unfold cellContourLabel
          rw [e]
          exact minimumSource_minimal T.1 _
        have hzc : z a ≤ z c := by
          rcases lt_trichotomy c a with hac | hac | hac
          · exact (hprior c hac).le
          · rw [hac]
          · by_contra! hlt
            exact hbelow ⟨c, hac, by dsimp [m]; omega, hlt⟩
        have hmin' := cellContourLabel_min T (contourAdvance j a)
        change minLabel T.1 ≤ z a at hmin'
        omega
      apply q_source_pointBeforeCut hn T j a ha
      · exact (cellSuccessor_none T _).mpr hmin
      · exact (cellSuccessor_none T _).mpr (heq.symm.trans hmin)
      · intro c hca hcs
        have hzc := (cellSuccessor_none T _).mp hcs
        change z c = minLabel T.1 at hzc
        have hh := hprior c hca
        change z a < z c at hh
        omega
  · rw [ite_eq_right heq]
    have ham : a < m := by
      by_contra! he
      have ham : a = m := by dsimp [m] at ha he ⊢; omega
      exact heq (congrArg z ham)
    obtain ⟨b, hab, hbm, hb, hseg⟩ := first_weakly_lower_label z
      (cellContourLabel_step T j) (show z a > z a - 1 by omega) ham (by omega)
    have hblt := hbm.trans_lt hm
    have hs := cellSuccessor_of_firstDrop T j hab (by dsimp [m] at hbm; omega) hb
      (fun c hac hcb => ne_of_gt (hseg c hac.le hcb))
    refine ⟨b, hblt, hb, ?_, ?_⟩
    · intro c hcb
      change z b < z c
      rcases lt_or_ge c a with hac | hac
      · have hh := hprior c hac
        change z a < z c at hh
        omega
      · rw [hb]
        exact hseg c hac hcb
    · apply q_source_lastArc hn T j a b hab hblt hs
      intro k hkr hk hcs
      split at hcs
      · rename_i hkb
        have hlabel := ((cellSuccessor_some_iff T _ _).mp hcs).1
        change z b = z (b - 1 - k) - 1 at hlabel
        have hh := hprior (b - 1 - k) (by omega)
        change z a < z (b - 1 - k) at hh
        omega
      · rename_i hkb
        let c := b + (n - 1 - 1 - k)
        have hbc : b ≤ c := by dsimp [c]; omega
        have hcm : c ≤ m := by dsimp [c, m]; omega
        have hlabel := ((cellSuccessor_some_iff T _ _).mp hcs).1
        change z b = z c - 1 at hlabel
        have hcb : b < c := by
          by_contra! hh
          have he : b = c := by omega
          rw [he] at hlabel
          omega
        have hcm' : c < m := by
          by_contra! hh
          have he : c = m := by omega
          rw [he] at hlabel
          omega
        obtain ⟨e, hce, hem, he, hes⟩ := first_weakly_lower_label z
          (cellContourLabel_step T j) (show z c > z c - 1 by omega) hcm' (by omega)
        have hs' := cellSuccessor_of_firstDrop T j hce (by dsimp [m] at hem; omega) he
          (fun d hcd hde => ne_of_gt (hes d hcd.le hde))
        rw [hcs, Option.some.injEq] at hs'
        have := contourAdvance_inj j hblt (hem.trans_lt hm) hs'
        omega

theorem firstReturn_contourGap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (h : cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j) :
    let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
    ∃ k : ℕ, (q ^ k) (cornerHead T j) = targetDart ((finRotate (n - 1)).symm j) ∧
      ∀ l : ℕ, l < k → ∀ i, (q ^ l) (cornerHead T j) ≠ targetDart i := by
  let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
  let z (r : ℕ) := cellContourLabel T (contourAdvance j r)
  let m := n - 1 - 1
  obtain ⟨hh, hz⟩ := contourGap_head_source T j h
  have hz0 : z 0 = cellContourLabel T j := congrArg (cellContourLabel T) (contourAdvance_zero j)
  have hle : z m ≤ z 0 := hz.trans_eq hz0.symm
  let k := (z 0 - z m).toNat
  have hk : (k : ℤ) = z 0 - z m := Int.toNat_of_nonneg (by omega)
  have hpath (l : ℕ) (hl : l ≤ k) : ∃ a, a < n - 1 ∧ z a = z 0 - l ∧
      (∀ c, c < a → z a < z c) ∧ (q ^ l) (cornerHead T j) = sourceDart (contourAdvance j a) := by
    induction l with
    | zero =>
      refine ⟨0, j.pos, by simp, fun c hc => (Nat.not_lt_zero c hc).elim, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply, hh, contourAdvance_zero]
    | succ l ih =>
      obtain ⟨a, ha, hza, hprior, hq⟩ := ih (by omega)
      have hml : z m < z a := by omega
      have hs := q_source_at_first_label hn T j a ha hprior hml.le
      change (if z a = z m then _ else _) at hs
      rw [ite_eq_right (ne_of_gt hml)] at hs
      obtain ⟨b, hb, hzb, hmin, hd⟩ := hs
      change z b = z a - 1 at hzb
      refine ⟨b, hb, by omega, hmin, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hq]
      exact hd
  obtain ⟨a, ha, hza, hprior, hq⟩ := hpath k le_rfl
  have he : z a = z m := by omega
  have hs := q_source_at_first_label hn T j a ha hprior he.ge
  change (if z a = z m then _ else _) at hs
  rw [ite_eq_left he] at hs
  refine ⟨k + 1, ?_, ?_⟩
  · rw [pow_succ', Equiv.Perm.mul_apply, hq]
    exact hs
  · intro l hl i
    obtain ⟨b, _, _, _, hb⟩ := hpath l (by omega)
    rw [hb]
    exact (targetDart_ne_sourceDart i _).symm

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxContourReturns.
/-!
# Returns to a vertex in the tree contour

Between two consecutive visits to one vertex, parent-child steps stay in one
component of the tree with that vertex removed.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.PlaneTree

theorem parent_or_child_of_dist_one (u v : List ℕ) (h : graphDist u v = 1) :
    (∃ i, v = u ++ [i]) ∨ ∃ i, u = v ++ [i] := by
  let a := lca u v
  have hu : a <+: u := lca_prefix_left u v
  have hv : a <+: v := lca_prefix_right u v
  have ha : 1 + 2 * a.length = u.length + v.length := h ▸ graphDist_add_two_lca u v
  have hule := hu.length_le
  have hvle := hv.length_le
  by_cases he : a.length = u.length
  · have hau := hu.eq_of_length he
    obtain ⟨s, hs⟩ := hv
    symm at hs
    rw [hau] at hs
    have hl : s.length = 1 := by rw [hs, List.length_append] at ha; omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
    exact Or.inl ⟨i, hs⟩
  · have hav := hv.eq_of_length (by omega)
    obtain ⟨s, hs⟩ := hu
    symm at hs
    rw [hav] at hs
    have hl : s.length = 1 := by rw [hs, List.length_append] at ha; omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
    exact Or.inr ⟨i, hs⟩

def addressBranch (u v : List ℕ) : Option ℕ := by
  classical
  exact if u <+: v then (v.drop u.length).head? else none

theorem addressBranch_child (u : List ℕ) (i : ℕ) :
    addressBranch u (u ++ [i]) = some i := by
  unfold addressBranch
  rw [ite_eq_left ⟨[i], rfl⟩, List.drop_left]
  rfl

theorem addressBranch_parent (u : List ℕ) (i : ℕ) :
    addressBranch (u ++ [i]) u = none := by
  unfold addressBranch
  apply ite_eq_right
  intro h
  have hl := h.length_le
  simp at hl

theorem addressBranch_append (u v : List ℕ) (i : ℕ)
    (hv : v ≠ u) (hi : v ++ [i] ≠ u) : addressBranch u (v ++ [i]) = addressBranch u v := by
  unfold addressBranch
  by_cases h : u <+: v
  · have h' : u <+: v ++ [i] := h.trans ⟨[i], rfl⟩
    rw [ite_eq_left h, ite_eq_left h', List.drop_append_of_le_length h.length_le]
    have hn : v.drop u.length ≠ [] := by
      intro he
      exact hv (h.eq_of_length_le (List.drop_eq_nil_iff.mp he)).symm
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hn
    rw [hx]
    rfl
  · have hn : ¬ u <+: v ++ [i] := by
      intro h'
      have hlen : u.length ≤ v.length := by
        by_contra! hb
        have hl := h'.length_le
        have he : u.length = (v ++ [i]).length := by simp at hl ⊢; omega
        exact hi (h'.eq_of_length he).symm
      have hp := (List.prefix_take_iff.mpr ⟨h', hlen⟩ : u <+: (v ++ [i]).take v.length)
      exact h (by simpa only [List.take_left] using hp)
    rw [ite_eq_right h, ite_eq_right hn]

theorem addressBranch_step {u v w : List ℕ} (h : graphDist v w = 1)
    (hv : v ≠ u) (hw : w ≠ u) : addressBranch u v = addressBranch u w := by
  rcases parent_or_child_of_dist_one v w h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (addressBranch_append u v i hv hw).symm
  · exact addressBranch_append u w i hw hv

theorem addressBranch_inj_of_neighbors {u v w : List ℕ}
    (hv : graphDist u v = 1) (hw : graphDist u w = 1)
    (he : addressBranch u v = addressBranch u w) : v = w := by
  rcases parent_or_child_of_dist_one u v hv with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases parent_or_child_of_dist_one u w hw with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hi, hj, addressBranch_child, addressBranch_child, Option.some.injEq] at he
    rw [hi, hj, he]
  · rw [hi, addressBranch_child, hj, addressBranch_parent] at he
    contradiction
  · rw [hj, addressBranch_child, hi, addressBranch_parent] at he
    contradiction
  · have heq := congrArg List.dropLast (hi.symm.trans hj)
    simpa using heq

theorem contourAdvance_succ {N : ℕ} (i : Fin N) (k : ℕ) :
    finRotate N (contourAdvance i k) = contourAdvance i (k + 1) := by
  apply (finRotate N).symm.injective
  rw [Equiv.symm_apply_apply, ← contourAdvance_pred, contourAdvance_add,
    show k + 1 + (N - 1) = k + N by have := i.pos; omega, contourAdvance_period]

theorem formPerm_of_filter_rotated {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (p : α → Bool) (k : ℕ) (hk : k ≤ l.length) :
    ((l.rotate k).filter p).formPerm = (l.filter p).formPerm := by
  rw [List.rotate_eq_drop_append_take hk]
  have he : l.filter p = (l.take k).filter p ++ (l.drop k).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  symm
  apply List.formPerm_eq_of_isRotated (hl.filter p)
  rw [he, List.filter_append]
  exact List.isRotated_append

theorem rotatedFinRange_get {N : ℕ} (i : Fin N) (k : ℕ)
    (hk : k < ((List.finRange N).rotate i.1).length) :
    ((List.finRange N).rotate i.1)[k] = contourAdvance i k := by
  rw [List.getElem_rotate, List.getElem_finRange]
  apply Fin.ext
  simp only [List.length_finRange, contourAdvance, Fin.val_cast]
  rw [Nat.add_comm i.1]

theorem firstVisit_formPerm {N : ℕ} (i : Fin N) (p : Fin N → Bool) (hi : p i = true) :
    ∃ r, 0 < r ∧ r ≤ N ∧ ((List.finRange N).filter p).formPerm i = contourAdvance i r ∧
      ∀ k, 0 < k → k < r → p (contourAdvance i k) = false := by
  let l := (List.finRange N).rotate i.1
  have hlen : l.length = N := by simp [l]
  have h0 : 0 < l.length := by rw [hlen]; exact i.pos
  have hhead : l[0] = i := (rotatedFinRange_get i 0 h0).trans (contourAdvance_zero i)
  have hl : l = i :: l.drop 1 := by
    rw [← hhead]
    simpa only [List.drop_zero] using List.drop_eq_getElem_cons h0
  let ts := l.drop 1
  have hnd : l.Nodup := List.nodup_rotate.mpr (List.nodup_finRange _)
  have hfil : l.filter p = i :: ts.filter p := by
    conv_lhs => rw [hl, List.filter_cons_of_pos hi]
  have hnext : ((List.finRange N).filter p).formPerm i = (ts.find? p).getD i := by
    rw [← formPerm_of_filter_rotated _ (List.nodup_finRange N) p i.1 (by simp)]
    change (l.filter p).formPerm i = _
    rw [← cyclicListSuccessor_eq_formPerm _ (hnd.filter p) _ (by rw [hfil]; simp), hfil]
    change cyclicListSuccessor ([] ++ i :: ts.filter p) i = _
    rw [cyclicListSuccessor_endBlock [] _ _ (by simp)]
    simp
  have ht (k : ℕ) (hk : k < ts.length) : ts[k] = contourAdvance i (k + 1) := by
    simp only [ts, List.getElem_drop]
    exact (rotatedFinRange_get i (1 + k) _).trans (congrArg (contourAdvance i) (Nat.add_comm 1 k))
  have htlen : ts.length = N - 1 := by simp only [ts, List.length_drop, hlen]
  cases hfind : ts.find? p with
  | none =>
    refine ⟨N, i.pos, le_rfl, ?_, ?_⟩
    · rw [hnext, hfind, contourAdvance_full]
      rfl
    · intro k hk hkN
      have h := List.find?_eq_none.mp hfind (ts[k - 1]'(by omega)) (List.getElem_mem (by omega))
      rw [ht, show k - 1 + 1 = k by omega] at h
      exact Bool.eq_false_iff.mpr h
  | some j =>
    obtain ⟨_, k, hk, he, hj⟩ := List.find?_eq_some_iff_getElem.mp hfind
    rw [ht] at he
    refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
    · rw [hnext, hfind, he]
      rfl
    · intro a ha hak
      have h := hj (a - 1) (by omega)
      rw [ht, show a - 1 + 1 = a by omega] at h
      cases hp : p (contourAdvance i a) with
      | false => rfl
      | true =>
        rw [hp] at h
        contradiction

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxIncidence.
/-!
# Counting the vertices of an incidence graph

A connected graph whose edges are covered by an indexed family of incidences has
at most one more vertex than the size of the family.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

def indexedIncidenceGraph {I W B : Type*} (w : I → W) (b : I → B) :
    SimpleGraph (W ⊕ B) where
  Adj x y := ∃ i, (x = Sum.inl (w i) ∧ y = Sum.inr (b i)) ∨
                  (y = Sum.inl (w i) ∧ x = Sum.inr (b i))
  symm := by
    constructor
    rintro x y ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
  loopless := by
    constructor
    rintro x ⟨i, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    all_goals
      have he := hx.symm.trans hy
      cases he

theorem indexedIncidenceGraph_adj {I W B : Type*} (w : I → W) (b : I → B) (i : I) :
    (indexedIncidenceGraph w b).Adj (Sum.inl (w i)) (Sum.inr (b i)) :=
  ⟨i, Or.inl ⟨rfl, rfl⟩⟩

def indexedIncidenceEdge {I W B : Type*} (w : I → W) (b : I → B) (i : I) :
    (indexedIncidenceGraph w b).edgeSet :=
  ⟨s(Sum.inl (w i), Sum.inr (b i)), indexedIncidenceGraph_adj w b i⟩

theorem indexedIncidenceEdge_surjective {I W B : Type*} (w : I → W) (b : I → B) :
    Function.Surjective (indexedIncidenceEdge w b) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (indexedIncidenceGraph w b).Adj x y at he
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · exact ⟨i, rfl⟩
    · exact ⟨i, Subtype.ext Sym2.eq_swap⟩

theorem card_of_connected_indexedIncidenceGraph {I W B : Type*}
    [Finite I] [Finite W] [Finite B] (w : I → W) (b : I → B)
    (h : (indexedIncidenceGraph w b).Connected) :
    Nat.card W + Nat.card B ≤ Nat.card I + 1 := by
  rw [← Nat.card_sum]
  have he := Nat.card_le_card_of_surjective _ (indexedIncidenceEdge_surjective w b)
  exact h.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right he 1)

theorem indexedIncidenceGraph_connected_of_rotation {N : ℕ} {W B : Type*}
    (hN : 0 < N) (w : Fin N → W) (b : Fin N → B)
    (hw : Function.Surjective w) (hb : Function.Surjective b)
    (β : Equiv.Perm (Fin N)) (hbβ : ∀ i, b (β i) = b i)
    (hwβ : ∀ i, w (finRotate N (β i)) = w i) :
    (indexedIncidenceGraph w b).Connected := by
  let G := indexedIncidenceGraph w b
  let z : Fin N := ⟨0, hN⟩
  have hstep (i : Fin N) : G.Reachable (Sum.inl (w i)) (Sum.inl (w (finRotate N i))) := by
    let j := β.symm i
    have hji : β j = i := β.apply_symm_apply i
    have he := (indexedIncidenceGraph_adj w b i).reachable
    have he' := (indexedIncidenceGraph_adj w b j).symm.reachable
    rw [← hbβ j, hji] at he'
    rw [← hwβ j, hji] at he'
    exact he.trans he'
  have hwalk (k : ℕ) : G.Reachable (Sum.inl (w z)) (Sum.inl (w ((finRotate N)^[k] z))) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  have hall (i : Fin N) : G.Reachable (Sum.inl (w z)) (Sum.inl (w i)) := by
    have he : finCycle i z = i := by
      apply Fin.ext
      change (0 + i.1) % N = i.1
      simp [Nat.mod_eq_of_lt i.2]
    rw [← he]
    simpa only [finCycle_eq_finRotate_iterate] using hwalk i.1
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl (w z), ?_⟩
  rintro (u | v)
  · obtain ⟨i, rfl⟩ := hw u
    exact hall i
  · obtain ⟨i, rfl⟩ := hb v
    exact (hall i).trans (indexedIncidenceGraph_adj w b i).reachable

end GrowthFragmentationMartingales.P61.Mobile

end

section

-- Adapted from BGW.RandomMaps.LabelledMobileAuxBlackVisits.
/-!
# Black-vertex orbits of the expanded contour

Rotating to the next visit to a white vertex and taking the preceding black visit
preserves the adjacent black vertex. The connected incidence graph and the tree's
size formula show that each black vertex gives exactly one orbit.
-/

namespace GrowthFragmentationMartingales.P61.Mobile

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)

def cellWhiteCorner {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    ExpandedWhiteVertex (jsExpandEven T.1.tree) :=
  expandedWhiteCorner T.1 (sourceCorner T.1 (cellSource T i))

theorem cellWhiteCorner_eq_iff {n K : ℕ} (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) : cellWhiteCorner T i = cellWhiteCorner T j ↔
    whiteContourLeaf T.1 (cellSource T i) = whiteContourLeaf T.1 (cellSource T j) := by
  exact (expandedLeafEquiv T.1.tree).injective.eq_iff.symm

def cellWhiteAddress {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) : List ℕ :=
  (cellWhiteCorner T i).1.1

def cellBlackAddress {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) : List ℕ :=
  (expandedBlackCorner T i).1.1

theorem cellBlackAddress_ne_white {n K : ℕ} (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) : cellBlackAddress T i ≠ cellWhiteAddress T j := by
  intro h
  have hwhite := (cellWhiteCorner T j).2
  change Even (cellWhiteAddress T j).length at hwhite
  rw [← h] at hwhite
  exact (expandedBlackCorner T i).2 hwhite

theorem white_black_dist {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    graphDist (cellWhiteAddress T i) (cellBlackAddress T i) = 1 := by
  exact List.isChain_iff_getElem.mp (isChain_vertexContour _) (2 * i.1) (blackCorner_bound T i)

theorem black_nextWhite_dist {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    graphDist (cellBlackAddress T i) (cellWhiteAddress T (contourAdvance i 1)) = 1 := by
  let t := jsExpandEven T.1.tree
  let N := n - 1
  have hi : i.1 < N := i.2
  have hlen : t.vertexContour.length = 2 * N + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hlast : 2 * i.1 + 1 + 1 < t.vertexContour.length := by rw [hlen]; omega
  have h := List.isChain_iff_getElem.mp (isChain_vertexContour t) (2 * i.1 + 1) hlast
  change graphDist (cellBlackAddress T i) (t.vertexContour[2 * i.1 + 1 + 1]'hlast) = 1 at h
  by_cases hsucc : i.1 + 1 < N
  · have hidx : 2 * i.1 + 1 + 1 = 2 * (contourAdvance i 1).val := by
      change _ = 2 * ((i.1 + 1) % N)
      rw [Nat.mod_eq_of_lt hsucc]
      omega
    convert h using 2
    exact congrArg t.vertexContour.get (Fin.ext hidx.symm)
  · have hN : i.1 + 1 = N := by omega
    have hidx : (contourAdvance i 1).val = 0 := by change (i.1 + 1) % N = 0; rw [hN, Nat.mod_self]
    have hhead : t.vertexContour[2 * (contourAdvance i 1).val]? = some [] := by
      rw [hidx, Nat.mul_zero, ← List.head?_eq_getElem?, head?_vertexContour]
    have htail : t.vertexContour[2 * i.1 + 1 + 1]? = some [] := by
      have he := getLast?_vertexContour t
      rw [List.getLast?_eq_getElem?, hlen, show 2 * N + 1 - 1 = 2 * i.1 + 1 + 1 by omega] at he
      exact he
    have hbound : 2 * (contourAdvance i 1).val < t.vertexContour.length :=
      mobileContour_white_bound T.1 (sourceCorner T.1 (cellSource T (contourAdvance i 1)))
    have heq : (some (cellWhiteAddress T (contourAdvance i 1))) =
        some (t.vertexContour[2 * i.1 + 1 + 1]'hlast) := by
      change some (t.vertexContour[2 * (contourAdvance i 1).val]'hbound) = _
      rw [← List.getElem?_eq_getElem hbound, hhead, ← List.getElem?_eq_getElem hlast, htail]
    rw [Option.some.inj heq]
    exact h

theorem nextWhiteVisit_preserves {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    whiteContourLeaf T.1 (cellSource T (nextWhiteVisit T i)) =
      whiteContourLeaf T.1 (cellSource T i) := by
  classical
  have hmem : i ∈ whiteVisitCorners T (whiteContourLeaf T.1 (cellSource T i)) := by
    simp [whiteVisitCorners]
  have hnext := List.formPerm_apply_mem_of_mem hmem
  change nextWhiteVisit T i ∈ whiteVisitCorners T (whiteContourLeaf T.1 (cellSource T i)) at hnext
  simpa [whiteVisitCorners] using hnext

theorem nextWhiteVisit_bijective {n K : ℕ} (T : LabelledMobileCell n K) :
    Function.Bijective (nextWhiteVisit T) := by
  have hin : Function.Injective (nextWhiteVisit T) := by
    intro i j h
    have hwhite := (nextWhiteVisit_preserves T i).symm.trans
      (h ▸ nextWhiteVisit_preserves T j)
    unfold nextWhiteVisit at h
    rw [hwhite] at h
    exact (List.formPerm _).injective h
  exact ⟨hin, Finite.surjective_of_injective hin⟩

theorem previousBlackVisit_preserves {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    expandedBlackCorner T (previousBlackVisit T i) = expandedBlackCorner T i := by
  classical
  let w := cellWhiteAddress T i
  let p (j : Fin (n - 1)) := decide (whiteContourLeaf T.1 (cellSource T j) =
    whiteContourLeaf T.1 (cellSource T i))
  obtain ⟨r, hr, _, hs, hprior⟩ := firstVisit_formPerm i p (by simp [p])
  change nextWhiteVisit T i = contourAdvance i r at hs
  have hw : cellWhiteAddress T (contourAdvance i r) = w := by
    rw [← hs]
    exact congrArg (fun v : ExpandedWhiteVertex (jsExpandEven T.1.tree) => v.1.1)
      ((cellWhiteCorner_eq_iff T _ _).mpr (nextWhiteVisit_preserves T i))
  have hnot (k : ℕ) (hk : 0 < k) (hkr : k < r) : cellWhiteAddress T (contourAdvance i k) ≠ w := by
    intro he
    have h := (cellWhiteCorner_eq_iff T _ i).mp (Subtype.ext (Subtype.ext he))
    have hp : p (contourAdvance i k) = true := decide_eq_true h
    have hh := hprior k hk hkr
    rw [hp] at hh
    contradiction
  have hbranch (k : ℕ) (hk : k < r) :
      addressBranch w (cellBlackAddress T (contourAdvance i k)) =
        addressBranch w (cellBlackAddress T i) := by
    induction k with
    | zero => rw [contourAdvance_zero]
    | succ k ih =>
      let a := contourAdvance i k
      let b := contourAdvance i (k + 1)
      have h₁ : graphDist (cellBlackAddress T a) (cellWhiteAddress T b) = 1 := by
        simpa only [a, b, contourAdvance_add] using black_nextWhite_dist T a
      have hn := hnot (k + 1) (by omega) hk
      calc
        _ = addressBranch w (cellWhiteAddress T b) :=
          (addressBranch_step (white_black_dist T b) hn (cellBlackAddress_ne_white T _ _)).symm
        _ = addressBranch w (cellBlackAddress T a) :=
          (addressBranch_step h₁ (cellBlackAddress_ne_white T _ _) hn).symm
        _ = _ := ih (by omega)
  let d := contourAdvance i (r - 1)
  have hd : d = previousBlackVisit T i := by
    apply (finRotate (n - 1)).injective
    rw [previousBlackVisit, Equiv.apply_symm_apply, contourAdvance_succ,
      show r - 1 + 1 = r by omega]
    exact hs.symm
  have hd' : contourAdvance d 1 = contourAdvance i r := by
    change contourAdvance (contourAdvance i (r - 1)) 1 = _
    rw [contourAdvance_add, show r - 1 + 1 = r by omega]
  have hdAdj : graphDist w (cellBlackAddress T d) = 1 := by
    rw [graphDist_comm, ← hw, ← hd']
    exact black_nextWhite_dist T d
  rw [← hd]
  exact Subtype.ext (Subtype.ext (addressBranch_inj_of_neighbors hdAdj (white_black_dist T i)
    (hbranch (r - 1) (by omega))))

theorem previousBlackVisit_orbits {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) :
    (∃ k : ℕ, (previousBlackVisit T)^[k] i = j) ↔
      expandedBlackCorner T i = expandedBlackCorner T j := by
  classical
  let N := n - 1
  let C := jsExpandEven T.1.tree
  let w (i : Fin N) := whiteContourLeaf T.1 (cellSource T i)
  let β : Equiv.Perm (Fin N) := (Equiv.ofBijective _ (nextWhiteVisit_bijective T)).trans
    (finRotate N).symm
  let g := expandedBlackCorner T
  have hβ (i : Fin N) : β i = previousBlackVisit T i := rfl
  have hw : Function.Surjective w := by
    intro u
    obtain ⟨a, ha⟩ := whiteContourLeaf_surjective T.1 (by have := T.2.1; omega) u
    exact ⟨Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) a, ha⟩
  let b := orbit β
  have hb : Function.Surjective b := Quotient.exists_rep
  have hp : ∀ i, b (β i) = b i :=
    fun i => Quotient.sound ((Equiv.Perm.SameCycle.refl β i).pow_left (n := 1))
  have hConn : (indexedIncidenceGraph w b).Connected :=
    indexedIncidenceGraph_connected_of_rotation (by dsimp [N]; omega) w b hw hb β hp
      (fun k => (congrArg w ((finRotate N).apply_symm_apply (nextWhiteVisit T k))).trans
        (nextWhiteVisit_preserves T k))
  have hsize := card_of_connected_indexedIncidenceGraph w b hConn
  have hsum : Nat.card (LeafVertex T.1.tree) + Nat.card (ExpandedBlackVertex C) = n := by
    rw [Nat.card_congr (expandedLeafEquiv T.1.tree).symm, ← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl (fun v : C.Vertex => Even v.1.length)),
      Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex,
      show C.size = n from (size_jsExpandEven _).trans T.2.1]
  have hle : Nat.card (OrbitClass β) ≤ Nat.card (ExpandedBlackVertex C) := by
    rw [Nat.card_fin] at hsize
    dsimp only [N] at hsize
    omega
  have hiter (k : ℕ) (i : Fin N) : g ((β ^ k) i) = g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hβ]
      exact (previousBlackVisit_preserves T _).trans ih
  let G : OrbitClass β → ExpandedBlackVertex C := Quotient.lift g (by
    intro a d h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    exact (hiter k a).symm)
  have hG : Function.Surjective G := by
    intro v
    obtain ⟨i, rfl⟩ := expandedBlackCorner_surjective T v
    exact ⟨b i, rfl⟩
  have hcard := le_antisymm hle (Nat.card_le_card_of_surjective G hG)
  let e : OrbitClass β ≃ ExpandedBlackVertex C :=
    (Finite.equivFin (OrbitClass β)).trans (Finite.equivFinOfCardEq hcard.symm).symm
  have hin : Function.Injective G := by
    have hs : Function.Surjective (e.symm ∘ G) := e.symm.surjective.comp hG
    exact fun _ _ h => (Finite.injective_iff_surjective.mpr hs) (congrArg e.symm h)
  have hpow (k : ℕ) (a : Fin N) : (β ^ k) a = (previousBlackVisit T)^[k] a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', hβ, ih]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hpow] at hk
    exact (hiter k i).symm.trans (congrArg g hk)
  · intro he
    have h := Quotient.eq.mp (hin (show G (b i) = G (b j) from he))
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, (hpow k i).symm.trans hk⟩

theorem bdgjsRawRotation_genus_zero {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) :
    Nat.card (OrbitClass (insertedCornerPermutation hn T)) +
      Nat.card (OrbitClass ((pairedDartPerm (n - 1)).trans
        (insertedCornerPermutation hn T))) = n - 1 + 2 := by
  classical
  let C := jsExpandEven T.1.tree
  let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
  let f (i : Fin (n - 1)) := orbit q (targetDart i)
  let g := expandedBlackCorner T
  have hw : Nat.card (ExpandedWhiteVertex C) = K :=
    (Nat.card_congr (expandedLeafEquiv T.1.tree)).trans ((natCard_leaves _).trans T.2.2)
  have hsum : Nat.card (ExpandedWhiteVertex C) + Nat.card (ExpandedBlackVertex C) = n := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun v : C.Vertex => Even v.1.length)),
      Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex,
      show C.size = n from (size_jsExpandEven _).trans T.2.1]
  suffices hcycles : ∀ i j, f i = f j ↔ g i = g j by
    let rep (x : OrbitClass q) := Classical.choose (face_has_targetDart hn T x)
    have hrep (x : OrbitClass q) : f (rep x) = x :=
      Classical.choose_spec (face_has_targetDart hn T x)
    let E : OrbitClass q ≃ ExpandedBlackVertex C := Equiv.ofBijective (g ∘ rep) (by
      constructor
      · intro a b h
        exact (hrep a).symm.trans (((hcycles _ _).mpr h).trans (hrep b))
      · intro b
        obtain ⟨i, rfl⟩ := expandedBlackCorner_surjective T b
        exact ⟨f i, (hcycles _ _).mp (hrep _)⟩)
    rw [Nat.card_congr (insertedOrbitEquiv hn T), Finite.card_option, natCard_leaves, T.2.2]
    change K + 1 + Nat.card (OrbitClass q) = _
    rw [Nat.card_congr E, hw] at *
    omega
  suffices hgap :
      (∀ j, cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j →
        ∃ k : ℕ, (q ^ k) (cornerHead T j) = targetDart ((finRotate (n - 1)).symm j) ∧
          ∀ l : ℕ, l < k → ∀ i, (q ^ l) (cornerHead T j) ≠ targetDart i) ∧
      (∀ i j, (∃ k : ℕ, (previousBlackVisit T)^[k] i = j) ↔ g i = g j) by
    intro i j
    exact (face_orbit_iff_iterate_of_firstReturn q (previousBlackVisit T)
      (firstReturn_of_contourGap hn T rfl hgap.1) i j).trans (hgap.2 i j)
  exact ⟨firstReturn_contourGap hn T, previousBlackVisit_orbits hn T⟩

end GrowthFragmentationMartingales.P61.Mobile

end
