/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.MarkedForest.Proof
public import BGW.Tree.DegreeCount
public import BGW.Tree.AttachedForestHeight
public import BGW.Tree.VertexFinite

@[expose] public section

open BGW BGW.PlaneTree BGW.StableTrees.LeafConditioning
open scoped ENNReal

namespace GrowthFragmentationMartingales.P61

/-- A tree with a marked position in its depth-first degree word. -/
abbrev MarkedTree (m : ℕ) := {t : PlaneTree // t.size = m + 1} × Fin (m + 1)

/-- The code presented starting at the marked position. -/
def markedWord {m : ℕ} (T : MarkedTree m) : List ℤ := T.1.1.increments.rotate T.2

/-- The weight of a marked tree with the factor at the mark omitted. -/
noncomputable def markedTreeWeight (w : ℕ → ℝ≥0∞) (ℓ j : ℕ) {m : ℕ} (T : MarkedTree m) : ℝ≥0∞ :=
  if (markedWord T).head? = some ((ℓ : ℤ) - 1) ∧ T.1.1.degreeCount 0 = j then
    walkWeight w (markedWord T).tail
  else 0

private def markedBridgeConsEquiv (m ℓ : ℕ) :
    {x : bridgeWords (m + 1) // x.1.head? = some ((ℓ : ℤ) - 1)} ≃ forestBridgeWords ℓ m where
  toFun x := ⟨x.1.1.tail, by
    obtain ⟨⟨xs, hlen, hge, hsum⟩, hh⟩ := x
    cases xs with
    | nil => simp at hh
    | cons a xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      refine ⟨by simpa using hlen, fun b hb => hge b (List.mem_cons_of_mem _ hb), ?_⟩
      simp only [List.sum_cons] at hsum
      simpa only [List.tail_cons] using (show xs.sum = -(ℓ : ℤ) by omega)⟩
  invFun x := ⟨⟨((ℓ : ℤ) - 1) :: x.1, by
    obtain ⟨xs, hlen, hge, hsum⟩ := x
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hge a ha
    · simp only [List.sum_cons, hsum]
      omega⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨⟨xs, _⟩, hx⟩ := x
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst a
      rfl
  right_inv _ := rfl

private noncomputable def bridgeVectorEquiv (ℓ m : ℕ) :
    {ω : Fin m → ℕ // ∑ i, ω i + ℓ = m} ≃ forestBridgeWords ℓ m :=
  Equiv.ofBijective
    (fun ω => ⟨stepWord ω.1, (stepWord_mem_forestBridgeWords_iff _).2 ω.2⟩)
    ⟨fun _ _ h => Subtype.ext (stepWord_injective (congrArg Subtype.val h)), by
      intro x
      obtain ⟨ω, hω⟩ := exists_stepWord_eq_of_entries x.2.1 x.2.2.1
      have hh : stepWord ω ∈ forestBridgeWords ℓ m := hω ▸ x.2
      exact ⟨⟨ω, (stepWord_mem_forestBridgeWords_iff _).1 hh⟩, Subtype.ext hω⟩⟩

private theorem degreeCount_zero_eq_filter {m : ℕ} (ω : Fin m → ℕ) :
    wordDegreeCount (stepWord ω) 0 = (Finset.univ.filter fun i => ω i = 0).card := by
  rw [wordDegreeCount_stepWord]
  calc
    (List.ofFn ω).count 0 = (List.finRange m).countP (fun i => decide (ω i = 0)) := by
      rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map]
      rfl
    _ = _ := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
        ((List.nodup_finRange m).filter (fun i => decide (ω i = 0))), ← List.filter_toFinset]
      simp


/-- The selected letter is the degree of the selected depth-first vertex, minus one. -/
theorem markedWord_head_degreeAt {m : ℕ} (T : MarkedTree m) :
    let t := T.1.1
    let i : Fin t.size := ⟨T.2.1, by change T.2.1 < T.1.1.size; rw [T.1.2]; exact T.2.2⟩
    (markedWord T).head? = some ((t.degreeAt (t.dfsEquiv i).1 : ℤ) - 1) := by
  intro t i
  have hi : (i : ℕ) < t.increments.length := by simpa only [length_increments] using i.2
  unfold markedWord
  rw [List.head?_rotate (n := i.1) hi]
  change t.increments[i.1]? = _
  rw [increments, ← map_degreeAt_vertices, List.getElem?_map, List.getElem?_map]
  have hv : i.1 < t.vertices.length := by simpa only [length_vertices] using i.2
  rw [List.getElem?_eq_getElem hv, dfsEquiv_apply_val]
  rfl

/-- Deleting the selected letter in the rotated word amounts to deleting one
occurrence of its degree in the original degree multiset. -/
theorem markedTreeWeight_eq_erase (w : ℕ → ℝ≥0∞) (ℓ j : ℕ) {m : ℕ} (T : MarkedTree m) :
    let t := T.1.1
    let i : Fin t.size := ⟨T.2.1, by change T.2.1 < T.1.1.size; rw [T.1.2]; exact T.2.2⟩
    markedTreeWeight w ℓ j T =
      if t.degreeAt (t.dfsEquiv i).1 = ℓ ∧ t.degreeCount 0 = j then
        ((t.degrees.erase ℓ).map w).prod else 0 := by
  intro t i
  have hh := markedWord_head_degreeAt T
  have hcond : ((markedWord T).head? = some ((ℓ : ℤ) - 1) ∧ t.degreeCount 0 = j) ↔
      (t.degreeAt (t.dfsEquiv i).1 = ℓ ∧ t.degreeCount 0 = j) := by
    rw [hh]
    simp only [Option.some.injEq, sub_left_inj, Nat.cast_inj]
    rfl
  by_cases h : t.degreeAt (t.dfsEquiv i).1 = ℓ ∧ t.degreeCount 0 = j
  · have hh' : (markedWord T).head? = some ((ℓ : ℤ) - 1) := (hcond.mpr h).1
    unfold markedTreeWeight
    rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    let L := t.degrees.rotate i.1
    have hL : markedWord T = L.map (fun d : ℕ => (d : ℤ) - 1) := by
      exact (List.map_rotate _ _ _).symm
    have hhead : L.head? = some ℓ := by
      rw [hL, List.head?_map] at hh'
      cases hL' : L.head? with
      | none => simp [hL'] at hh'
      | some a =>
        simp only [hL', Option.map_some, Option.some.injEq] at hh' ⊢
        omega
    have hrot := List.rotate_perm t.degrees i.1
    change List.Perm L t.degrees at hrot
    have he : L.erase ℓ = L.tail := by
      cases hL' : L with
      | nil => simp
      | cons a xs =>
        simp only [hL', List.head?_cons, Option.some.injEq] at hhead
        subst a
        simp
    rw [hL]
    calc
      _ = ((L.erase ℓ).map w).prod := by
        rw [← List.map_tail, ← he, walkWeight, List.map_map]
        congr 2
        funext a
        simp
      _ = _ := ((hrot.erase ℓ).map w).prod_eq
  · unfold markedTreeWeight
    rw [ite_eq_right (hcond.not.mpr h), ite_eq_right h]

/-- The marked-tree cycle identity. Moving the marked step to the front and deleting
it produces the bridge of the remaining forest. -/
theorem sum_markedTreeWeight (w : ℕ → ℝ≥0∞) {ℓ : ℕ} (hℓ : 0 < ℓ) (m j : ℕ) :
    (ℓ : ℝ≥0∞) * ∑' T : MarkedTree m, markedTreeWeight w ℓ j T =
      (m : ℝ≥0∞) * forestLeafWeight w ℓ m j := by
  classical
  let F (x : bridgeWords (m + 1)) : ℝ≥0∞ :=
    if x.1.head? = some ((ℓ : ℤ) - 1) ∧ wordDegreeCount x.1 0 = j then
      walkWeight w x.1.tail else 0
  have h₁ : ∑' T : MarkedTree m, markedTreeWeight w ℓ j T = ∑' x, F x := by
    rw [← (shiftEquiv (m + 1)).tsum_eq F]
    apply tsum_congr
    intro T
    change markedTreeWeight w ℓ j T = F (shiftMap (m + 1) T)
    change (if (markedWord T).head? = some ((ℓ : ℤ) - 1) ∧ T.1.1.degreeCount 0 = j then
      walkWeight w (markedWord T).tail else 0) =
      (if (markedWord T).head? = some ((ℓ : ℤ) - 1) ∧ wordDegreeCount (markedWord T) 0 = j then
        walkWeight w (markedWord T).tail else 0)
    apply if_congr _ rfl rfl
    simp only [markedWord, wordDegreeCount_rotate, wordDegreeCount_increments]
  let e := markedBridgeConsEquiv m ℓ
  let G (x : forestBridgeWords ℓ m) : ℝ≥0∞ :=
    if wordDegreeCount x.1 0 = j then walkWeight w x.1 else 0
  have h₂ : ∑' x, F x = ∑' y, G y := by
    rw [← e.tsum_eq G]
    have hx : ∑' x : {x : bridgeWords (m + 1) // x.1.head? = some ((ℓ : ℤ) - 1)}, F x.1 =
        ∑' x, F x := by
      refine (tsum_subtype {x | x.1.head? = some ((ℓ : ℤ) - 1)} F).trans ?_
      apply tsum_congr
      intro x
      by_cases h : x.1.head? = some ((ℓ : ℤ) - 1) <;> simp [F, Set.indicator, h]
    rw [← hx]
    apply tsum_congr
    rintro ⟨⟨xs, _⟩, hh⟩
    cases xs with
    | nil => simp at hh
    | cons a xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      have hne : (ℓ : ℤ) - 1 ≠ -1 := by omega
      change (if (((ℓ : ℤ) - 1) :: xs).head? = some ((ℓ : ℤ) - 1) ∧
        wordDegreeCount (((ℓ : ℤ) - 1) :: xs) 0 = j then walkWeight w xs else 0) =
        (if wordDegreeCount xs 0 = j then walkWeight w xs else 0)
      simp [wordDegreeCount, hne]
  have h₃ : ∑' y, G y = ∑' ω : Fin m → ℕ,
      (leafMarkedForestBridges ℓ m j).indicator (fun ω => ∏ i, w (ω i)) ω := by
    rw [← (bridgeVectorEquiv ℓ m).tsum_eq G]
    let B : Set (Fin m → ℕ) := {ω | ∑ i, ω i + ℓ = m}
    let H (ω : Fin m → ℕ) := if wordDegreeCount (stepWord ω) 0 = j then
      walkWeight w (stepWord ω) else 0
    change (∑' ω : B, H ω.1) = _
    rw [tsum_subtype B H]
    apply tsum_congr
    intro ω
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_mem h]
      change (if wordDegreeCount (stepWord ω) 0 = j then walkWeight w (stepWord ω) else 0) = _
      rw [degreeCount_zero_eq_filter, walkWeight_stepWord]
      simp [leafMarkedForestBridges, Set.indicator, show ∑ i, ω i + ℓ = m from h]
    · rw [Set.indicator_of_notMem h]
      exact (Set.indicator_of_notMem (fun hx => h hx.1) _).symm
  rw [h₁, h₂, h₃]
  exact (MarkedForest.Proof.natCast_mul_forestLeafWeight_eq_natCast_mul_tsum_leafMarkedForestBridges
    w hℓ m j).symm

end GrowthFragmentationMartingales.P61
