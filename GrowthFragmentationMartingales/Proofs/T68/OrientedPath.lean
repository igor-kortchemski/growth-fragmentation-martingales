/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerTurn
public import GrowthFragmentationMartingales.Proofs.T68.PeelingRatios

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63
open scoped Classical NNReal ENNReal

namespace GrowthFragmentationMartingales.T68

/-- Discoveries carry only their increment. Gluings carry the discarded
half-perimeter and the orientation of the retained daughter. -/
inductive OrientedStep
  | discovery (increment : ℕ)
  | gluing (discarded : ℕ) (keepFront : Bool)
  deriving DecidableEq

instance : Countable OrientedStep :=
  Function.Injective.countable (f := fun
    | .discovery k => (Sum.inl k : ℕ ⊕ (ℕ × Bool))
    | .gluing j b => Sum.inr (j, b)) (by intro a b h; cases a <;> cases b <;> simp_all)

@[expose] def OrientedStep.increment : OrientedStep → ℤ
  | .discovery k => k
  | .gluing j _ => Int.negSucc j

@[expose] noncomputable def OrientedStep.rate (q : ℕ → ℝ≥0) (γ : ℝ) : OrientedStep → ℝ
  | .discovery k => stepLaw q γ k
  | .gluing j _ => stepLaw q γ (Int.negSucc j) / 2

/-- The categorical observation forgets the fair bit at a discovery. -/
@[expose] def OrientedStep.ofReference (z : ℤ × Bool) : OrientedStep :=
  if 0 ≤ z.1 then .discovery z.1.toNat
  else .gluing (-1 - z.1).toNat z.2

@[expose] noncomputable def gluingFront {m : BMap} (d : m.Dart) (c : List m.Dart) : List m.Dart :=
  (after d c).takeWhile (fun x => decide (x ≠ m.edge d))

@[expose] noncomputable def gluingBack {m : BMap} (d : m.Dart) (c : List m.Dart) : List m.Dart :=
  ((after d c).dropWhile (fun x => decide (x ≠ m.edge d))).drop 1

/-- Record the orientation by the daughter actually retained. A cemetery step
or a stationary watch produces no observation. -/
@[expose] noncomputable def orientedObservation (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (i : ℕ) : Option OrientedStep :=
  let old := A.distSeq m pick i
  let new := A.distSeq m pick (i + 1)
  match old.2, new.2 with
  | some c, some child =>
    if old.1 < new.1 then
      let e := A.explore m (new.1 - 1)
      match A.next m e with
      | none => none
      | some d =>
        if m.leftFace d ∉ e.faces then
          some (.discovery (m.faceDeg (m.leftFace d) / 2 - 1))
        else if child = gluingFront d c then
          some (.gluing ((gluingBack d c).length / 2) true)
        else
          some (.gluing ((gluingFront d c).length / 2) false)
    else none
  | _, _ => none

/-- A finite projected word is obtained by watching the frozen distinguished
cycle process, including its cemetery or stalled outcome. -/
@[expose] noncomputable def orientedPrefix (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (n : ℕ) :
    Fin n → Option OrientedStep :=
  fun i => orientedObservation A m pick i

theorem orientedPrefix_fibre (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) {n : ℕ} (word : Fin n → OrientedStep) :
    orientedPrefix A m pick n = (fun i => some (word i)) ↔
      ∀ i : Fin n, orientedObservation A m pick i = some (word i) :=
  ⟨fun h i => congrFun h i, funext⟩

/-- Inside the relative perimeter window the largest choice is strict. -/
theorem discarded_lt_retained_of_window {anchor retained discarded : ℕ}
    (hold : 4 * (retained + discarded + 1) ≤ 5 * anchor)
    (hnew : 3 * anchor ≤ 4 * retained) : discarded < retained := by omega

/-- If exactly the front daughter contains the mark, filtering the empty
cycles and taking the first marked cycle selects that daughter. -/
theorem find_marked_front {D : Type*} (mark : List D → Bool) {front back : List D}
    (hf : front ≠ []) (hm : mark front = true) :
    ([front, back].filter (· ≠ [])).find? mark = some front := by
  simp [hm, hf]

/-- The back daughter is selected if it contains the mark and the front
daughter does not. This includes an empty front daughter. -/
theorem find_marked_back {D : Type*} (mark : List D → Bool) {front back : List D}
    (hb : back ≠ []) (hm : mark back = true) (hf : mark front = false) :
    ([front, back].filter (· ≠ [])).find? mark = some back := by
  by_cases h : front = [] <;> simp [h, hb, hm, hf]

/-- The frozen watched-cycle recursion at the first time its dart is peeled. -/
theorem distSeq_succ_of_first (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart))
    {i n j : ℕ} {c : List m.Dart} {d : m.Dart}
    (hs : A.distSeq m pick i = (n, some c)) (hn : n ≤ j)
    (hd : A.next m (A.explore m j) = some d) (hc : d ∈ c)
    (hfirst : ∀ t, n ≤ t → t < j → ∀ a ∈ c, A.next m (A.explore m t) ≠ some a) :
    A.distSeq m pick (i + 1) =
      (j + 1, pick (peelHole (A.explore m j).faces d (after d c))) := by
  have he : ∃ t, n ≤ t ∧ ∃ a ∈ c, A.next m (A.explore m t) = some a :=
    ⟨j, hn, d, hc, hd⟩
  have hfind : Nat.find he = j := by
    refine le_antisymm (Nat.find_min' he ⟨hn, d, hc, hd⟩) (Nat.le_of_not_gt fun h => ?_)
    obtain ⟨ht, a, ha, ht'⟩ := Nat.find_spec he
    exact hfirst _ ht h a ha ht'
  simp only [EdgePeelingAlgorithm.distSeq, hs, EdgePeelingAlgorithm.distStep, dite_eq_left he, hfind, hd]

/-- The actual observation reads the given ordered gluing when the watch
advances and its selection retains a nonempty daughter. -/
theorem orientedObservation_gluing (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart))
    {i n j : ℕ} {c child : List m.Dart} {d : m.Dart}
    (hs : A.distSeq m pick i = (n, some c))
    (ht : A.distSeq m pick (i + 1) = (j + 1, some child)) (hn : n ≤ j)
    (hd : A.next m (A.explore m j) = some d) (hf : m.leftFace d ∈ (A.explore m j).faces) :
    orientedObservation A m pick i =
      if child = gluingFront d c then some (.gluing ((gluingBack d c).length / 2) true)
      else some (.gluing ((gluingFront d c).length / 2) false) := by
  simp [orientedObservation, hs, ht, Nat.lt_succ_of_le hn, hd, hf]

/-- The observation of a discovery carries the half-degree minus one. -/
theorem orientedObservation_discovery (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart))
    {i n j : ℕ} {c child : List m.Dart} {d : m.Dart}
    (hs : A.distSeq m pick i = (n, some c))
    (ht : A.distSeq m pick (i + 1) = (j + 1, some child)) (hn : n ≤ j)
    (hd : A.next m (A.explore m j) = some d) (hf : m.leftFace d ∉ (A.explore m j).faces) :
    orientedObservation A m pick i = some (.discovery (m.faceDeg (m.leftFace d) / 2 - 1)) := by
  simp [orientedObservation, hs, ht, Nat.lt_succ_of_le hn, hd, hf]

/-- For an actual gluing, the ordered pair in the observation is the one
passed to the frozen daughter selector. -/
theorem peelHole_eq_gluingDaughters {m : BMap} {faces : Set m.Face} {d : m.Dart}
    {c : List m.Dart} (hf : m.leftFace d ∈ faces) :
    peelHole faces d (after d c) = [gluingFront d c, gluingBack d c].filter (· ≠ []) := by
  simp only [peelHole, gluingFront, gluingBack, ite_eq_left hf]

/-- At the first watched gluing, the observable records the front orientation
if that daughter is nonempty and contains the infinite filling. -/
theorem infiniteObservation_gluing_front (A : EdgePeelingAlgorithm) (m : BMap)
    {i n j : ℕ} {c : List m.Dart} {d : m.Dart}
    (hs : A.distSeq m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) i = (n, some c))
    (hn : n ≤ j) (hd : A.next m (A.explore m j) = some d) (hc : d ∈ c)
    (hfirst : ∀ t, n ≤ t → t < j → ∀ a ∈ c, A.next m (A.explore m t) ≠ some a)
    (hf : m.leftFace d ∈ (A.explore m j).faces)
    (h : gluingFront d c ≠ []) (hInf : (m.toRootedMap.inside (gluingFront d c)).Infinite) :
    orientedObservation A m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) i =
      some (.gluing ((gluingBack d c).length / 2) true) := by
  have ht := distSeq_succ_of_first A m _ hs hn hd hc hfirst
  rw [peelHole_eq_gluingDaughters hf, EdgePeelingAlgorithm.pickInfinite,
    find_marked_front _ h (decide_eq_true hInf)] at ht
  rw [orientedObservation_gluing A m _ hs ht hn hd hf, ite_eq_left rfl]

/-- A finite front filling and an infinite back filling select the back
orientation under the frozen infinite selector. -/
theorem infiniteObservation_gluing_back (A : EdgePeelingAlgorithm) (m : BMap)
    {i n j : ℕ} {c : List m.Dart} {d : m.Dart}
    (hs : A.distSeq m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) i = (n, some c))
    (hn : n ≤ j) (hd : A.next m (A.explore m j) = some d) (hc : d ∈ c)
    (hfirst : ∀ t, n ≤ t → t < j → ∀ a ∈ c, A.next m (A.explore m t) ≠ some a)
    (hf : m.leftFace d ∈ (A.explore m j).faces)
    (h : gluingBack d c ≠ []) (hFin : (m.toRootedMap.inside (gluingFront d c)).Finite)
    (hInf : (m.toRootedMap.inside (gluingBack d c)).Infinite) :
    orientedObservation A m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) i =
      some (.gluing ((gluingFront d c).length / 2) false) := by
  have ht := distSeq_succ_of_first A m _ hs hn hd hc hfirst
  rw [peelHole_eq_gluingDaughters hf, EdgePeelingAlgorithm.pickInfinite,
    find_marked_back _ h (decide_eq_true hInf) (decide_eq_false hFin.not_infinite)] at ht
  have hne : gluingBack d c ≠ gluingFront d c := fun he => hInf (he.symm ▸ hFin)
  rw [orientedObservation_gluing A m _ hs ht hn hd hf, ite_eq_right hne]

/-- The pointed selector records the orientation of the daughter containing
the given marked vertex. -/
theorem pointedObservation_gluing (A : EdgePeelingAlgorithm) (p : PMap)
    {i n j : ℕ} {c : List p.map.Dart} {d : p.map.Dart}
    (hs : A.distSeq p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) i = (n, some c))
    (hn : n ≤ j) (hd : A.next p.map (A.explore p.map j) = some d) (hc : d ∈ c)
    (hfirst : ∀ t, n ≤ t → t < j → ∀ a ∈ c, A.next p.map (A.explore p.map t) ≠ some a)
    (hf : p.map.leftFace d ∈ (A.explore p.map j).faces) :
    (gluingFront d c ≠ [] → p.pt ∈ fillingVertices (gluingFront d c) →
      orientedObservation A p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) i =
        some (.gluing ((gluingBack d c).length / 2) true)) ∧
    (gluingBack d c ≠ [] → p.pt ∉ fillingVertices (gluingFront d c) →
      p.pt ∈ fillingVertices (gluingBack d c) →
      orientedObservation A p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) i =
        some (.gluing ((gluingFront d c).length / 2) false)) := by
  have ht := distSeq_succ_of_first A p.map _ hs hn hd hc hfirst
  rw [peelHole_eq_gluingDaughters hf, EdgePeelingAlgorithm.pickPointed] at ht
  constructor
  · intro hnonempty hm
    rw [find_marked_front _ hnonempty (decide_eq_true hm)] at ht
    rw [orientedObservation_gluing A p.map _ hs ht hn hd hf, ite_eq_left rfl]
  · intro hb hv hm
    rw [find_marked_back _ hb (decide_eq_true hm) (decide_eq_false hv)] at ht
    have hne : gluingBack d c ≠ gluingFront d c := fun he => hv (he ▸ hm)
    rw [orientedObservation_gluing A p.map _ hs ht hn hd hf, ite_eq_right hne]

/-- Witnesses for a non-cemetery step at the first peel of the watched cycle. -/
structure WatchedPeel (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (i : ℕ) where
  start : ℕ
  time : ℕ
  cycle : List m.Dart
  dart : m.Dart
  daughter : List m.Dart
  start_eq : A.distSeq m pick i = (start, some cycle)
  start_le : start ≤ time
  next_eq : A.next m (A.explore m time) = some dart
  dart_mem : dart ∈ cycle
  first : ∀ t, start ≤ t → t < time → ∀ a ∈ cycle, A.next m (A.explore m t) ≠ some a
  daughter_eq : pick (peelHole (A.explore m time).faces dart (after dart cycle)) = some daughter

/-- Classify the watched peel and record the retained daughter at a gluing. -/
@[expose] noncomputable def WatchedPeel.letter {A : EdgePeelingAlgorithm} {m : BMap}
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ} (T : WatchedPeel A m pick i) :
    OrientedStep :=
  if m.leftFace T.dart ∉ (A.explore m T.time).faces then
    .discovery (m.faceDeg (m.leftFace T.dart) / 2 - 1)
  else if T.daughter = gluingFront T.dart T.cycle then
    .gluing ((gluingBack T.dart T.cycle).length / 2) true
  else .gluing ((gluingFront T.dart T.cycle).length / 2) false

theorem WatchedPeel.observe {A : EdgePeelingAlgorithm} {m : BMap}
    {pick : List (List m.Dart) → Option (List m.Dart)} {i : ℕ} (T : WatchedPeel A m pick i) :
    orientedObservation A m pick i = some T.letter := by
  have H := distSeq_succ_of_first A m pick T.start_eq T.start_le T.next_eq T.dart_mem T.first
  rw [T.daughter_eq] at H
  by_cases h : m.leftFace T.dart ∈ (A.explore m T.time).faces
  · rw [orientedObservation_gluing A m pick T.start_eq H T.start_le T.next_eq h,
      WatchedPeel.letter, ite_eq_right (not_not_intro h)]
    split <;> rfl
  · rw [orientedObservation_discovery A m pick T.start_eq H T.start_le T.next_eq h,
      WatchedPeel.letter, ite_eq_left h]

/-- Every non-cemetery observed letter comes from a watched peel, at the
least time a side of the current cycle is selected. -/
theorem orientedObservation_eq_some_iff (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (i : ℕ) (s : OrientedStep) :
    orientedObservation A m pick i = some s ↔
      ∃ T : WatchedPeel A m pick i, T.letter = s := by
  constructor
  · intro hs
    rcases hstart : A.distSeq m pick i with ⟨n, _ | c⟩
    · simp [orientedObservation, hstart] at hs
    · by_cases hw : ∃ t, n ≤ t ∧ ∃ a ∈ c, A.next m (A.explore m t) = some a
      · let j := Nat.find hw
        obtain ⟨hn, d, hm, hd⟩ := Nat.find_spec hw
        have hfirst (t : ℕ) (hnt : n ≤ t) (ht : t < j) (a : m.Dart) (ha : a ∈ c) :
            A.next m (A.explore m t) ≠ some a :=
          fun he => (Nat.find_min hw ht) ⟨hnt, a, ha, he⟩
        have hnext := distSeq_succ_of_first A m pick hstart hn hd hm hfirst
        cases hdaughter : pick (peelHole (A.explore m j).faces d (after d c)) with
        | none =>
          change A.distSeq m pick (i + 1) = (j + 1, _) at hnext
          rw [hdaughter] at hnext
          simp [orientedObservation, hstart, hnext] at hs
        | some child =>
          let T : WatchedPeel A m pick i := ⟨n, j, c, d, child, hstart, hn, hd, hm, hfirst, hdaughter⟩
          exact ⟨T, Option.some.inj (T.observe.symm.trans hs)⟩
      · have ht : A.distSeq m pick (i + 1) = (n, some c) := by
          simp [EdgePeelingAlgorithm.distSeq, hstart, EdgePeelingAlgorithm.distStep, hw]
        simp [orientedObservation, hstart, ht] at hs
  · rintro ⟨T, hT⟩
    rw [T.observe, hT]

/-- The singleton fibre of an oriented word is precisely the event that
each successive watched peel has the indicated discovery or oriented gluing.
The selector in the witnesses is the frozen selector for the law at hand. -/
theorem orientedPrefix_fibre_iff_watched (A : EdgePeelingAlgorithm) (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) {n : ℕ} (word : Fin n → OrientedStep) :
    orientedPrefix A m pick n = (fun i => some (word i)) ↔
      ∀ i : Fin n, ∃ T : WatchedPeel A m pick i, T.letter = word i := by
  rw [orientedPrefix_fibre]
  exact forall_congr' fun i => orientedObservation_eq_some_iff A m pick i (word i)

/-- After a gluing whose retained half-perimeter stays in the relative
window, the discarded hole stays below half the initial perimeter. -/
theorem discarded_below_half_of_window {anchor retained discarded : ℕ}
    (hold : 4 * (retained + discarded + 1) ≤ 5 * anchor)
    (hnew : 3 * anchor ≤ 4 * retained) : 2 * discarded < anchor := by omega

/-- If every side hole is below half the starting perimeter, a retained
daughter in the relative window remains the strict largest hole. In
particular, the focused exploration can ignore the other fillings. -/
theorem strictLargest_after_replacing {D : Type*} {l r : List (List D)}
    {retained discarded : List D} {anchor p j : ℕ}
    (hp : retained.length = 2 * p) (hj : discarded.length = 2 * j)
    (cold : 4 * (p + j + 1) ≤ 5 * anchor) (cnew : 3 * anchor ≤ 4 * p)
    (hside : ∀ b ∈ l ++ r, b.length ≤ anchor)
    {daughters : List (List D)}
    (hd : daughters = [retained, discarded] ∨ daughters = [discarded, retained]) :
    ∀ b ∈ l ++ daughters.filter (· ≠ []) ++ r, b ≠ retained → b.length < retained.length := by
  intro b hb hne
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · have h := hside b (List.mem_append_left _ hb)
      omega
    · have hmem := (List.mem_filter.mp hb).1
      have he : b = discarded := by
        rcases hd with rfl | rfl
        · simpa [hne] using hmem
        · simpa [hne] using hmem
      subst b
      have h := discarded_lt_retained_of_window cold cnew
      omega
  · have h := hside b (List.mem_append_right _ hb)
    omega

/-- Perimeters generated by an oriented word, without truncating negative
walk locations. Relative localization ensures that these locations are live. -/
@[expose] def referencePerimeter (p : ℕ) {n : ℕ} (word : Fin n → OrientedStep) (i : ℕ) : ℤ :=
  (p : ℤ) + ∑ j : Fin n, if j.val < i then (word j).increment else 0

/-- The arithmetic constraints on the two holes in an admissible gluing.
The retained location is live and the discarded half-perimeter is less
than half the initial perimeter. Zero is allowed on the discarded side. -/
theorem admissible_gluing_perimeters {p : ℕ} (hp : 0 < p) {n : ℕ}
    (word : Fin n → OrientedStep) (i : Fin n) (j : ℕ) (b : Bool)
    (hi : word i = .gluing j b)
    (hwin : ∀ t ≤ n, 3 * (p : ℤ) ≤ 4 * referencePerimeter p word t ∧
      4 * referencePerimeter p word t ≤ 5 * (p : ℤ)) :
    ∃ retained : ℕ, 0 < retained ∧ referencePerimeter p word (i.val + 1) = retained ∧
      referencePerimeter p word i.val = ((retained + j + 1 : ℕ) : ℤ) ∧ 2 * j < p := by
  let T (t : ℕ) := referencePerimeter p word t
  have he : T (i.val + 1) = T i.val + Int.negSucc j := by
    have H (k : Fin n) :
        (if k.val < i.val + 1 then (word k).increment else 0) =
          (if k.val < i.val then (word k).increment else 0) +
            if k = i then Int.negSucc j else 0 := by
      by_cases h : k = i
      · subst k
        simp [hi, OrientedStep.increment]
      · have hn : k.val ≠ i.val := fun he => h (Fin.ext he)
        by_cases hl : k.val < i.val
        · simp [hl, Nat.lt_succ_of_lt hl, h]
        · have hh : ¬ k.val < i.val + 1 := by omega
          simp [hl, hh, h]
    simp only [T, referencePerimeter, H, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_assoc]
  have hl := (hwin (i.val + 1) i.isLt).1
  have hu := (hwin i.val i.isLt.le).2
  have hk : 0 < T (i.val + 1) := by change 3 * (p : ℤ) ≤ 4 * T (i.val + 1) at hl; omega
  have hc : ((T (i.val + 1)).toNat : ℤ) = T (i.val + 1) := Int.toNat_of_nonneg hk.le
  change 4 * T i.val ≤ 5 * (p : ℤ) at hu
  refine ⟨(T (i.val + 1)).toNat, by omega, hc.symm, ?_, ?_⟩
  · change T i.val = _
    push_cast
    omega
  · change 3 * (p : ℤ) ≤ 4 * T (i.val + 1) at hl
    omega

end GrowthFragmentationMartingales.T68
