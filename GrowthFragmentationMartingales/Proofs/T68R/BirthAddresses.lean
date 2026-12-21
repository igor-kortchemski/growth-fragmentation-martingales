/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellDepth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

/-- At the birth of a retained daughter, split the parent's current
address. The daughter and the continuing parent are both retained. -/
@[expose] def extendBirthAddress (a : Ulam → List Bool) : Ulam → Ulam → List Bool
  | [], u => a u
  | j :: v, u =>
    if u = v then a v ++ [false]
    else if u = j :: v then a v ++ [true]
    else a u

private def EarlierParent (F : Finset Ulam) : List Ulam → Prop
  | [] => True
  | [] :: _ => False
  | (j :: u) :: l => u ∈ F ∧ j :: u ∉ F ∧ EarlierParent (insert (j :: u) F) l

/-- The state in a branch after a list of births is obtained from the
filtered word for that branch by keeping the same leading bit. The
initial states only have to agree up to that bit on occupied labels. -/
private theorem foldl_extendBirthAddress_prefix_filter
    {F : Finset Ulam} {l : List Ulam} (hL : EarlierParent F l)
    (S : Set Ulam) [DecidablePred (· ∈ S)]
    (hS : ∀ i u, i :: u ∈ l → (i :: u ∈ S ↔ u ∈ S))
    (bit : Bool) {f g : Ulam → List Bool}
    (hinit : ∀ v ∈ F, v ∈ S → f v = bit :: g v)
    {v : Ulam} (hv : v ∈ F ∪ l.toFinset) (hvS : v ∈ S) :
    l.foldl extendBirthAddress f v =
      bit :: (l.filter fun u => decide (u ∈ S)).foldl extendBirthAddress g v := by
  induction l generalizing F f g with
  | nil => exact hinit v (by simpa using hv) hvS
  | cons w l ih =>
    cases w with
    | nil => exact False.elim hL
    | cons i u =>
      obtain ⟨huF, _, htail⟩ := hL
      have hSt j w (hw : j :: w ∈ l) := hS j w (List.mem_cons_of_mem _ hw)
      have hs := hS i u (List.mem_cons_self ..)
      have hv' : v ∈ insert (i :: u) F ∪ l.toFinset := by
        simpa only [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using hv
      by_cases hwS : i :: u ∈ S
      · simp only [List.foldl_cons, List.filter_cons, decide_eq_true_eq, ite_eq_left hwS]
        apply ih htail hSt _ hv'
        intro w hw hwS'
        by_cases H₁ : w = u
        · simp only [extendBirthAddress, ite_eq_left H₁, hinit u huF (hs.mp hwS), List.cons_append]
        by_cases H₂ : w = i :: u
        · simp only [extendBirthAddress, ite_eq_right H₁, ite_eq_left H₂, hinit u huF (hs.mp hwS),
            List.cons_append]
        simpa only [extendBirthAddress, ite_eq_right H₁, ite_eq_right H₂] using
          hinit w ((Finset.mem_insert.mp hw).resolve_left H₂) hwS'
      · simp only [List.foldl_cons, List.filter_cons, decide_eq_true_eq, ite_eq_right hwS]
        apply ih htail hSt _ hv'
        intro w hw hwS'
        have H₂ : w ≠ i :: u := fun h => hwS (h ▸ hwS')
        have H₁ : w ≠ u := fun h => hwS (hs.mpr (h ▸ hwS'))
        simpa only [extendBirthAddress, H₁, H₂, ite_false] using
          hinit w ((Finset.mem_insert.mp hw).resolve_left H₂) hwS'

private def AddressAntichain (F : Finset Ulam) (a : Ulam → List Bool) : Prop :=
  ∀ ⦃u v⦄, u ∈ F → v ∈ F → u ≠ v → ¬ a u <+: a v

private theorem extendBirthAddress_antichain {F : Finset Ulam} {a : Ulam → List Bool}
    (h : AddressAntichain F a) {j : ℕ} {u : Ulam} (hu : u ∈ F) (hj : j :: u ∉ F) :
    AddressAntichain (insert (j :: u) F) (extendBirthAddress a (j :: u)) := by
  intro v w hv hw hvw
  have hne : j :: u ≠ u := fun h => by have H := congrArg List.length h; simp at H
  let orig (v : Ulam) := if v = j :: u then u else v
  have hmem {v : Ulam} (hv : v ∈ insert (j :: u) F) : orig v ∈ F := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simpa [orig] using hu
    · have hvt : v ≠ j :: u := fun he => hj (he ▸ hv)
      simp [orig, hvt, hv]
  have hpre (v : Ulam) : a (orig v) <+: extendBirthAddress a (j :: u) v := by
    by_cases h₁ : v = j :: u
    · subst v
      simp [orig, extendBirthAddress, hne]
    · by_cases h₂ : v = u
      · subst v
        simp [orig, extendBirthAddress]
      · simp [orig, extendBirthAddress, h₁, h₂]
  by_cases he : orig v = orig w
  · have H : (v = j :: u ∧ w = u) ∨ (v = u ∧ w = j :: u) := by
      by_cases h₁ : v = j :: u <;> by_cases h₂ : w = j :: u
      · exact (hvw (h₁.trans h₂.symm)).elim
      · exact Or.inl ⟨h₁, by simpa [orig, h₁, h₂] using he.symm⟩
      · exact Or.inr ⟨by simpa [orig, h₁, h₂] using he, h₂⟩
      · exact (hvw (by simpa [orig, h₁, h₂] using he)).elim
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [extendBirthAddress, hne]
  · intro hp
    rcases List.prefix_or_prefix_of_prefix ((hpre v).trans hp) (hpre w) with H | H
    · exact h (hmem hv) (hmem hw) he H
    · exact h (hmem hw) (hmem hv) (fun he' => he he'.symm) H

private theorem foldl_extendBirthAddress_antichain {F : Finset Ulam} {a : Ulam → List Bool}
    {l : List Ulam} (hl : EarlierParent F l) (ha : AddressAntichain F a) :
    AddressAntichain (F ∪ l.toFinset) (l.foldl extendBirthAddress a) := by
  induction l generalizing F a with
  | nil => simpa using ha
  | cons v l ih =>
    cases v with
    | nil => exact False.elim hl
    | cons j u =>
      obtain ⟨hu, hj, hl⟩ := hl
      have H := ih hl (extendBirthAddress_antichain ha hu hj)
      simpa only [List.toFinset_cons, Finset.union_insert, Finset.insert_union, List.foldl_cons] using H

private theorem earlierParent_of_sorted {F : Finset Ulam} {l : List Ulam}
    (hn : l.Nodup) (hF : Disjoint F l.toFinset) (hnil : [] ∉ l)
    (hp : ∀ j u, j :: u ∈ l → u ∈ F ∨ u ∈ l)
    {r : Ulam → Ulam → Prop} (hs : l.Pairwise r)
    (hr : ∀ j u, j :: u ∈ l → ¬ r (j :: u) u) : EarlierParent F l := by
  induction l generalizing F with
  | nil => trivial
  | cons v l ih =>
    cases v with
    | nil => exact (hnil (List.mem_cons_self ..)).elim
    | cons j u =>
      obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.mp hs
      have hu : u ∈ F := (hp j u (List.mem_cons_self ..)).resolve_right fun hu => by
        rcases List.mem_cons.mp hu with he | hu
        · have H := congrArg List.length he; simp at H
        · exact hr j u (List.mem_cons_self ..) (hs₁ _ hu)
      have hd : j :: u ∉ F := fun hv =>
        Finset.disjoint_left.mp hF hv (List.mem_toFinset.mpr (List.mem_cons_self ..))
      refine ⟨hu, hd, ih (List.nodup_cons.mp hn).2 ?_ (fun h => hnil (List.mem_cons_of_mem _ h)) ?_ hs₂
        (fun i v hv => hr i v (List.mem_cons_of_mem _ hv))⟩
      · rw [Finset.disjoint_left]
        intro v hv hvl
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp hvl)
        · exact Finset.disjoint_left.mp hF hv (List.mem_toFinset.mpr
            (List.mem_cons_of_mem _ (List.mem_toFinset.mp hvl)))
      · intro i v hv
        rcases hp i v (List.mem_cons_of_mem _ hv) with he | he
        · exact Or.inl (Finset.mem_insert_of_mem he)
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl (Finset.mem_insert_self ..)
          · exact Or.inr he

private theorem foldl_extendBirthAddress_length (l : List Ulam) (a : Ulam → List Bool) (C : ℕ)
    (h : ∀ u, (a u).length ≤ C) (u : Ulam) :
    (l.foldl extendBirthAddress a u).length ≤ C + l.length := by
  induction l generalizing a C with
  | nil => simpa using h u
  | cons v l ih =>
    have H (w : Ulam) : (extendBirthAddress a v w).length ≤ C + 1 := by
      cases v with
      | nil => exact (h w).trans (Nat.le_succ _)
      | cons j v =>
        by_cases h₁ : w = v
        · simpa [extendBirthAddress, h₁] using h v
        · by_cases h₂ : w = j :: v
          · simpa [extendBirthAddress, h₁, h₂] using h v
          · simpa [extendBirthAddress, h₁, h₂] using (h w).trans (Nat.le_succ C)
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih _ _ H

/-- The non-root cells born by the observation time whose birth passes
the ancestral cutoff. Cells which retire later still count as past births. -/
@[expose] def retainedBirths (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) : Set Ulam :=
  {u | u ≠ [] ∧ birthTime α x y ζ u ≤ t ∧ cellRetainedAtAge α x y ζ b u 0}

theorem finite_retainedBirths {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : {u : Ulam | ∃ s ≤ t, b < cellAt α x y ζ u s}.Finite) :
    (retainedBirths α x b y ζ t).Finite :=
  (finite_retained_births_on_compact h).subset fun _ hu => hu.2

@[expose] noncomputable def birthKey (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam) :
    ℝ≥0∞ ×ₗ ℕ :=
  toLex (birthTime α x y ζ u, Encodable.encode u)

private theorem birthKey_injective (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) :
    Function.Injective (birthKey α x y ζ) :=
  fun _ _ h => Encodable.encode_injective (congrArg (fun z : ℝ≥0∞ ×ₗ ℕ => (ofLex z).2) h)

private instance (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) :
    IsTrans Ulam (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v) :=
  ⟨fun _ _ _ => le_trans⟩

private instance (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) :
    Std.Antisymm (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v) :=
  ⟨fun _ _ h h' => birthKey_injective α x y ζ (le_antisymm h h')⟩

private instance (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) :
    Std.Total (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v) :=
  ⟨fun u v => le_total (birthKey α x y ζ u) (birthKey α x y ζ v)⟩

private noncomputable def birthSorted (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (F : Finset Ulam) : List Ulam :=
  F.sort (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v)

private theorem birthSorted_nodup (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (F : Finset Ulam) :
    (birthSorted α x y ζ F).Nodup :=
  Finset.sort_nodup F (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v)

private theorem birthSorted_pairwise (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (F : Finset Ulam) :
    (birthSorted α x y ζ F).Pairwise (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v) :=
  Finset.pairwise_sort F _

private theorem mem_birthSorted (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (F : Finset Ulam)
    (u : Ulam) : u ∈ birthSorted α x y ζ F ↔ u ∈ F :=
  Finset.mem_sort _

/-- The retained births in time order. The encoding of the Ulam labels
breaks ties at simultaneous births. -/
noncomputable def retainedBirthHistory (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) : List Ulam :=
  if h : (retainedBirths α x b y ζ t).Finite then birthSorted α x y ζ h.toFinset else []

theorem retainedBirthHistory_eq_nil_of_not_finite {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : ¬ (retainedBirths α x b y ζ t).Finite) :
    retainedBirthHistory α x b y ζ t = [] := by
  rw [retainedBirthHistory, dite_eq_right h]

theorem mem_retainedBirthHistory {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : (retainedBirths α x b y ζ t).Finite) (u : Ulam) :
    u ∈ retainedBirthHistory α x b y ζ t ↔ u ∈ retainedBirths α x b y ζ t := by
  rw [retainedBirthHistory, dite_eq_left h, mem_birthSorted, h.mem_toFinset]

theorem retainedBirthHistory_nodup (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    (retainedBirthHistory α x b y ζ t).Nodup := by
  unfold retainedBirthHistory
  split
  · exact birthSorted_nodup _ _ _ _ _
  · exact List.nodup_nil

theorem retainedBirthHistory_pairwise (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    (retainedBirthHistory α x b y ζ t).Pairwise (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v) := by
  unfold retainedBirthHistory
  split
  · exact birthSorted_pairwise _ _ _ _ _
  · exact .nil

/-- The retained birth word is determined by its membership and
chronological order. -/
theorem eq_retainedBirthHistory_of_spec {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (hf : (retainedBirths α x b y ζ t).Finite) (l : List Ulam)
    (hn : l.Nodup) (hs : l.Pairwise (fun u v => birthKey α x y ζ u ≤ birthKey α x y ζ v))
    (hm : ∀ u, u ∈ l ↔ u ∈ retainedBirths α x b y ζ t) :
    l = retainedBirthHistory α x b y ζ t := by
  have he : l.toFinset = hf.toFinset := by
    ext u
    rw [List.mem_toFinset, hf.mem_toFinset, hm]
  rw [retainedBirthHistory, dite_eq_left hf, birthSorted, ← he]
  exact ((List.toFinset_sort _ hn).mpr hs).symm

private theorem cellRetainedAtAge_zero {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {u : Ulam} {s : ℝ≥0} (h : cellRetainedAtAge α x y ζ b u s) :
    cellRetainedAtAge α x y ζ b u 0 := by
  cases u with
  | nil => exact fun t ht => h t (ht.trans bot_le)
  | cons j u => exact ⟨fun t ht => h.1 t (ht.trans bot_le), h.2⟩

theorem birthTime_parent_lt {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {j : ℕ} {u : Ulam} {t : ℝ≥0} (h : birthTime α x y ζ (j :: u) ≤ t) :
    birthTime α x y ζ u < birthTime α x y ζ (j :: u) := by
  let f := cell α x y ζ u
  have hj : negJumpTime f j ≤ birthTime α x y ζ (j :: u) := le_add_self
  have hj' : negJumpTime f j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hj.trans h)
  obtain ⟨s, hs⟩ := N6.negJumpTime_ne_top_iff.mp hj'
  have hs' : 0 < s := by
    by_contra! hle
    have H := hs.1
    rw [le_antisymm hle zero_le, N6.negJump_zero] at H
    exact (lt_irrefl _) H
  have hp : birthTime α x y ζ u ≤ birthTime α x y ζ (j :: u) := le_self_add
  rw [birthTime, N6.negJumpTime_of_rank hs]
  exact ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.coe_ne_top (hp.trans h))
    (ENNReal.coe_pos.mpr hs').ne'

private theorem retainedBirthHistory_earlierParent {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : (retainedBirths α x b y ζ t).Finite) :
    EarlierParent {[]} (retainedBirthHistory α x b y ζ t) := by
  let l := retainedBirthHistory α x b y ζ t
  have hn : [] ∉ l := fun H => ((mem_retainedBirthHistory h []).mp H).1 rfl
  have hroot : Disjoint ({[]} : Finset Ulam) l.toFinset := by simpa using hn
  refine earlierParent_of_sorted (r := fun u v => birthTime α x y ζ u ≤ birthTime α x y ζ v)
    (retainedBirthHistory_nodup ..) hroot hn ?_
    ((retainedBirthHistory_pairwise ..).imp ?_) ?_
  · intro j u hu
    by_cases hnil : u = []
    · exact Or.inl (Finset.mem_singleton.mpr hnil)
    · obtain ⟨_, ht, hr⟩ := (mem_retainedBirthHistory h (j :: u)).mp hu
      exact Or.inr ((mem_retainedBirthHistory h u).mpr
        ⟨hnil, (birthTime_parent_lt ht).le.trans ht, cellRetainedAtAge_zero hr.2⟩)
  · exact fun hv => Prod.Lex.monotone_fst_ofLex hv
  · intro j u hu hle
    exact (not_lt_of_ge hle) (birthTime_parent_lt ((mem_retainedBirthHistory h (j :: u)).mp hu).2.1)

/-- The first chronological retained birth, when present, is a
daughter of the root. -/
theorem retainedBirthHistory_head_root_daughter {α x b : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0} {u : Ulam} {l : List Ulam}
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hword : retainedBirthHistory α x b y ζ t = u :: l) : ∃ j : ℕ, u = [j] := by
  have H := hword ▸ retainedBirthHistory_earlierParent hfin
  cases u with
  | nil => exact False.elim H
  | cons j u =>
    have hu : u = [] := Finset.mem_singleton.mp H.1
    exact ⟨j, congrArg (j :: ·) hu⟩

/-- The state of the binary addresses after all retained births at or
before the observation time. -/
@[expose] noncomputable def cellBirthAddress (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) : Ulam → List Bool :=
  (retainedBirthHistory α x b y ζ t).foldl extendBirthAddress (fun _ => [])

/-- After a first retained daughter of the root, strip the first bit
and read the subsequence of births in the selected branch. This word
identity is in the original Ulam labels. -/
theorem cellBirthAddress_at_first_split_filter
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} {j : ℕ} {l : List Ulam}
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hword : retainedBirthHistory α x b y ζ t = [j] :: l)
    (bit : Bool) {v : Ulam} (hv : v ∈ insert [] (([j] :: l).toFinset))
    (hvS : decide ([j] <:+ v) = bit) :
    cellBirthAddress α x b y ζ t v =
      bit :: (List.foldl extendBirthAddress (fun _ => [])
        (l.filter fun u => decide ([j] <:+ u) == bit) v) := by
  classical
  let S : Set Ulam := {u | decide ([j] <:+ u) = bit}
  have hL : EarlierParent {[]} ([j] :: l) := hword ▸ retainedBirthHistory_earlierParent hfin
  have hn := retainedBirthHistory_nodup α x b y ζ t
  rw [hword, List.nodup_cons] at hn
  have hS (i : ℕ) (u : Ulam) (hu : i :: u ∈ l) : i :: u ∈ S ↔ u ∈ S := by
    have H : [j] <:+ i :: u ↔ [j] <:+ u := by
      constructor
      · rintro ⟨p, hp⟩
        cases p with
        | nil =>
          change [j] = i :: u at hp
          exact (hn.1 (hp.symm ▸ hu)).elim
        | cons p q => exact ⟨q, (List.cons.inj hp).2⟩
      · rintro ⟨p, hp⟩
        exact ⟨i :: p, congrArg (i :: ·) hp⟩
    change (decide ([j] <:+ i :: u) = bit) ↔ (decide ([j] <:+ u) = bit)
    rw [Bool.decide_congr H]
  have hF (u : Ulam) (hu : u ∈ insert [j] ({[]} : Finset Ulam)) (hs : u ∈ S) :
      extendBirthAddress (fun _ => []) [j] u = [bit] := by
    change decide ([j] <:+ u) = bit at hs
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [extendBirthAddress, ← hs]
    · have he := Finset.mem_singleton.mp hu
      subst u
      simp [extendBirthAddress, ← hs]
  have hv' : v ∈ insert [j] ({[]} : Finset Ulam) ∪ l.toFinset := by
    simpa only [List.toFinset_cons, Finset.insert_union, Finset.singleton_union, Finset.insert_comm] using hv
  have he : (fun u => decide (u ∈ S)) = fun u => decide ([j] <:+ u) == bit := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp [S]
  rw [cellBirthAddress, hword, List.foldl_cons]
  simpa only [he] using foldl_extendBirthAddress_prefix_filter hL.2.2 S hS bit hF hv' hvS

/-- Occupied addresses, including earlier births that have since retired. -/
@[expose] noncomputable def bornLabels (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) : Finset Ulam :=
  insert [] (retainedBirthHistory α x b y ζ t).toFinset

/-- A retained birth has its parent among the labels that have
already been born. -/
theorem mem_bornLabels_parent {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (hfin : (retainedBirths α x b y ζ t).Finite)
    {i : ℕ} {u : Ulam} (hu : i :: u ∈ retainedBirthHistory α x b y ζ t) :
    u ∈ bornLabels α x b y ζ t := by
  obtain ⟨_, ht, hr⟩ := (mem_retainedBirthHistory hfin (i :: u)).mp hu
  by_cases h : u = []
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr
      ((mem_retainedBirthHistory hfin u).mpr
        ⟨h, (birthTime_parent_lt ht).le.trans ht, cellRetainedAtAge_zero hr.2⟩)))

/-- At each observation the addresses of born cells are prefix-incomparable. -/
theorem cellBirthAddress_not_prefix {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} {u v : Ulam}
    (hu : u ∈ bornLabels α x b y ζ t) (hv : v ∈ bornLabels α x b y ζ t) (hne : u ≠ v) :
    ¬ cellBirthAddress α x b y ζ t u <+: cellBirthAddress α x b y ζ t v := by
  let l := retainedBirthHistory α x b y ζ t
  have H : EarlierParent {[]} l := by
    by_cases h : (retainedBirths α x b y ζ t).Finite
    · exact retainedBirthHistory_earlierParent h
    · simp [l, retainedBirthHistory, h, EarlierParent]
  have ha : AddressAntichain {[]} (fun _ => []) := by
    intro u v hu hv hne
    exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
  have h := foldl_extendBirthAddress_antichain H ha
  have hu' : u ∈ ({[]} : Finset Ulam) ∪ l.toFinset := by
    simpa [bornLabels, l, Finset.singleton_union] using hu
  have hv' : v ∈ ({[]} : Finset Ulam) ∪ l.toFinset := by
    simpa [bornLabels, l, Finset.singleton_union] using hv
  exact h hu' hv' hne

theorem cellBirthAddress_injective (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    Function.Injective (fun u : bornLabels α x b y ζ t => cellBirthAddress α x b y ζ t u.val) := by
  intro u v h
  apply Subtype.ext
  change cellBirthAddress α x b y ζ t u.val = cellBirthAddress α x b y ζ t v.val at h
  exact not_not.mp fun hne => cellBirthAddress_not_prefix u.property v.property hne
    (h ▸ List.prefix_refl (cellBirthAddress α x b y ζ t u.val))

/-- The number of retained births so far bounds every binary depth. -/
theorem cellBirthAddress_length_le (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0)
    (u : Ulam) :
    (cellBirthAddress α x b y ζ t u).length ≤ (retainedBirthHistory α x b y ζ t).length := by
  simpa only [cellBirthAddress, zero_add] using
    foldl_extendBirthAddress_length (retainedBirthHistory α x b y ζ t) (fun _ => []) 0
      (fun _ => le_rfl) u

/-- A retained coordinate of the population in its original Ulam labels. -/
@[expose] noncomputable def retainedCellAt (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (u : Ulam) : ℝ :=
  if cellRetainedAtAge α x y ζ b u (t - (birthTime α x y ζ u).toNNReal)
  then cellAt α x y ζ u t else 0

/-- Read the retained cell population on binary addresses. -/
@[expose] noncomputable def cellBinaryReadout (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (a : List Bool) : ℝ :=
  if h : ∃ u : bornLabels α x b y ζ t, cellBirthAddress α x b y ζ t u.val = a
  then retainedCellAt α x b y ζ t h.choose.val else 0

theorem cellBinaryReadout_at_address (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (u : bornLabels α x b y ζ t) :
    cellBinaryReadout α x b y ζ t (cellBirthAddress α x b y ζ t u.val) =
      retainedCellAt α x b y ζ t u.val := by
  have h : ∃ v : bornLabels α x b y ζ t, cellBirthAddress α x b y ζ t v.val =
      cellBirthAddress α x b y ζ t u.val := ⟨u, rfl⟩
  rw [cellBinaryReadout, dite_eq_left h, cellBirthAddress_injective α x b y ζ t h.choose_spec]

theorem retainedCellAt_eq_zero_of_not_born {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : (retainedBirths α x b y ζ t).Finite) {u : Ulam}
    (hu : u ∉ bornLabels α x b y ζ t) :
    retainedCellAt α x b y ζ t u = 0 := by
  unfold retainedCellAt
  split
  · rename_i hret
    have hu' : u ≠ [] := fun he => hu (Finset.mem_insert.mpr (Or.inl he))
    have ht : ¬ birthTime α x y ζ u ≤ t := fun ht => hu (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr ((mem_retainedBirthHistory h u).mpr
        ⟨hu', ht, cellRetainedAtAge_zero hret⟩)))
    exact ite_eq_right ht
  · rfl

/-- Ranking the binary readout is exactly the original ancestry-cutoff
ranking, including multiplicities. -/
theorem rankFamily_cellBinaryReadout {α x b p : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : (retainedBirths α x b y ζ t).Finite) :
    rankFamily p (cellBinaryReadout α x b y ζ t) = rankedRetainedCellPath α x p b y ζ t := by
  rw [rankFamily_eq_of_injective_zero_extension p _ (cellBirthAddress_injective α x b y ζ t)
    (cellBinaryReadout α x b y ζ t) (fun a ha => by
      have hn : ¬ ∃ u : bornLabels α x b y ζ t, cellBirthAddress α x b y ζ t u.val = a := ha
      rw [cellBinaryReadout, dite_eq_right hn])]

  simp_rw [cellBinaryReadout_at_address]
  symm
  exact rankFamily_eq_of_injective_zero_extension p Subtype.val Subtype.coe_injective
    (retainedCellAt α x b y ζ t) (fun u hu => (retainedCellAt_eq_zero_of_not_born h
      (fun hv => hu ⟨⟨u, hv⟩, rfl⟩)).le)

theorem cellBinaryReadout_eq_zero_of_length_gt (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) {a : List Bool} (ha : (retainedBirthHistory α x b y ζ t).length < a.length) :
    cellBinaryReadout α x b y ζ t a = 0 := by
  rw [cellBinaryReadout, dite_eq_right]
  rintro ⟨u, hu⟩
  exact ha.not_ge (hu ▸ cellBirthAddress_length_le α x b y ζ t u.val)

private theorem filter_prefix_of_pairwise {A : Type*} (p : A → Bool) {l : List A}
    (h : l.Pairwise fun a b => p b = true → p a = true) : l.filter p <+: l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    cases hp : p a
    · have he : l.filter p = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by
          cases hpb : p b
          · exact Bool.false_ne_true
          · exact (Bool.false_ne_true (hp.symm.trans (ha b hb hpb))).elim
      simp [hp, he]
    · simpa only [List.filter_cons, hp, ite_true, List.cons_prefix_cons, true_and] using ih hl

/-- Recover an earlier observation's birth history by filtering the
later history at the earlier time. -/
theorem retainedBirthHistory_eq_filter {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {s t : ℝ≥0} (hs : s ≤ t) (h : (retainedBirths α x b y ζ t).Finite) :
    retainedBirthHistory α x b y ζ s = (retainedBirthHistory α x b y ζ t).filter
      (fun u => decide (birthTime α x y ζ u ≤ (s : ℝ≥0∞))) := by
  let l := retainedBirthHistory α x b y ζ t
  let p := fun u => decide (birthTime α x y ζ u ≤ (s : ℝ≥0∞))
  have hsfin : (retainedBirths α x b y ζ s).Finite :=
    h.subset fun _ hu => ⟨hu.1, hu.2.1.trans (ENNReal.coe_le_coe.mpr hs), hu.2.2⟩
  have he : (l.filter p).toFinset = hsfin.toFinset := by
    ext u
    rw [List.mem_toFinset, List.mem_filter, mem_retainedBirthHistory h, hsfin.mem_toFinset]
    change (u ≠ [] ∧ birthTime α x y ζ u ≤ t ∧ cellRetainedAtAge α x y ζ b u 0) ∧
        decide (birthTime α x y ζ u ≤ (s : ℝ≥0∞)) = true ↔
      u ≠ [] ∧ birthTime α x y ζ u ≤ s ∧ cellRetainedAtAge α x y ζ b u 0
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨⟨hu, _, hr⟩, ht⟩ => ⟨hu, ht, hr⟩,
      fun ⟨hu, ht, hr⟩ => ⟨⟨hu, ht.trans (ENNReal.coe_le_coe.mpr hs), hr⟩, ht⟩⟩
  have hsorted := retainedBirthHistory_pairwise α x b y ζ t
  rw [retainedBirthHistory, dite_eq_left hsfin, ← he]
  exact (List.toFinset_sort _ ((retainedBirthHistory_nodup α x b y ζ t).filter p)).mpr
    (hsorted.filter p)

/-- Sorting by birth time makes the history at an earlier observation a
prefix of the history at a later observation. -/
theorem retainedBirthHistory_prefix {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {s t : ℝ≥0} (hs : s ≤ t) (h : (retainedBirths α x b y ζ t).Finite) :
    retainedBirthHistory α x b y ζ s <+: retainedBirthHistory α x b y ζ t := by
  rw [retainedBirthHistory_eq_filter hs h]
  apply filter_prefix_of_pairwise
  exact (retainedBirthHistory_pairwise α x b y ζ t).imp fun hv hp =>
    decide_eq_true (Prod.Lex.monotone_fst_ofLex hv |>.trans (of_decide_eq_true hp))

/-- If extending the observation adds one retained birth, the two
addresses change by the same update as in a map split. -/
theorem cellBirthAddress_of_history_append {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {s t : ℝ≥0} {u : Ulam}
    (h : retainedBirthHistory α x b y ζ t = retainedBirthHistory α x b y ζ s ++ [u]) :
    cellBirthAddress α x b y ζ t = extendBirthAddress (cellBirthAddress α x b y ζ s) u := by
  rw [cellBirthAddress, h, List.foldl_append]
  rfl

/-- If all large cells observed by the horizon have encoding below
`D`, the retained binary depth is at most `D` on that horizon. -/
theorem cellBinaryReadout_eq_zero_of_encode_bound {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {T : ℝ≥0} {D : ℕ}
    (h : ∀ u : Ulam, (∃ t ≤ T, b < cellAt α x y ζ u t) → Encodable.encode u < D)
    {t : ℝ≥0} (ht : t ≤ T) {a : List Bool} (ha : D < a.length) :
    cellBinaryReadout α x b y ζ t a = 0 := by
  have H (u : Ulam) (hu : u ∈ retainedBirthHistory α x b y ζ t) : Encodable.encode u < D := by
    have hfin : (retainedBirths α x b y ζ t).Finite := by
      by_contra hf
      rw [retainedBirthHistory, dite_eq_right hf] at hu
      exact List.not_mem_nil hu
    obtain ⟨_, hb, hc⟩ := (mem_retainedBirthHistory hfin u).mp hu
    let r := birthTime α x y ζ u
    have hr : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have he : (r.toNNReal : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr
    refine h u ⟨r.toNNReal, (ENNReal.coe_le_coe.mp (he.trans_le hb)).trans ht, ?_⟩
    rw [cellAt, ite_eq_left he.ge]
    change b < cell α x y ζ u (r.toNNReal - r.toNNReal)
    rw [tsub_self]
    cases u with
    | nil => exact hc _ le_rfl
    | cons j u => exact hc.1 _ le_rfl
  let l := retainedBirthHistory α x b y ζ t
  have hcard : l.toFinset.card ≤ (Finset.range D).card := by
    exact Finset.card_le_card_of_injOn Encodable.encode (fun u hu => Finset.mem_range.mpr
      (H u (List.mem_toFinset.mp hu))) Encodable.encode_injective.injOn
  rw [List.toFinset_card_of_nodup (retainedBirthHistory_nodup α x b y ζ t), Finset.card_range] at hcard
  exact cellBinaryReadout_eq_zero_of_length_gt α x b y ζ t (hcard.trans_lt ha)

/-- Compact finiteness of the large cells gives tightness of the binary
split depth itself under any observation law with the stated coordinate data. -/
theorem tendsto_cellBinaryReadout_depth_tail
    {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    {y : W → Ulam → Path} {ζ : W → Ulam → ℝ≥0∞} (α x b : ℝ) (T : ℝ≥0)
    (hm : ∀ u t, Measurable (fun w => cellAt α x (y w) (ζ w) u t))
    (hrc : ∀ᵐ w ∂μ, ∀ u t, ContinuousWithinAt (cellAt α x (y w) (ζ w) u) (Ioi t) t)
    (hfin : ∀ᵐ w ∂μ, {u | ∃ t ≤ T, b < cellAt α x (y w) (ζ w) u t}.Finite) :
    Tendsto (fun D : ℕ => μ {w | ∃ a : List Bool, D < a.length ∧ ∃ t ≤ T,
      0 < cellBinaryReadout α x b (y w) (ζ w) t a}) atTop (𝓝 0) := by
  have H := tendsto_measure_deep_large_of_ae_finite (fun u : Ulam => Encodable.encode u + 1)
    (fun w u t => cellAt α x (y w) (ζ w) u t) T b hm hrc hfin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) fun D => ?_
  apply measure_mono
  rintro w ⟨a, ha, t, ht, hpos⟩
  by_contra hs
  have he (u : Ulam) (hu : ∃ t ≤ T, b < cellAt α x (y w) (ζ w) u t) : Encodable.encode u < D := by
    by_contra hle
    -- A rank of D is already outside the first D indices.
    exact hs ⟨u, by omega, hu⟩
  exact hpos.ne' (cellBinaryReadout_eq_zero_of_encode_bound he ht ha)

/-- The depth-zero coordinate is the original root until the first
retained birth. After that birth the empty address is permanently
retired. -/
theorem cellBinaryReadout_root (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    cellBinaryReadout α x b y ζ t [] =
      if retainedBirthHistory α x b y ζ t = [] then retainedCellAt α x b y ζ t [] else 0 := by
  let l := retainedBirthHistory α x b y ζ t
  have hroot : [] ∈ bornLabels α x b y ζ t := Finset.mem_insert_self ..
  have H (u : Ulam) (hu : u ∈ l) : u ≠ [] := by
    by_cases h : (retainedBirths α x b y ζ t).Finite
    · exact ((mem_retainedBirthHistory h u).mp hu).1
    · simp [l, retainedBirthHistory, h] at hu
  by_cases hl : l = []
  · rw [ite_eq_left hl]
    have he : cellBirthAddress α x b y ζ t [] = [] := by
      change l.foldl extendBirthAddress (fun _ => []) [] = []
      rw [hl]
      rfl
    simpa only [he] using cellBinaryReadout_at_address α x b y ζ t ⟨[], hroot⟩
  · rw [ite_eq_right hl, cellBinaryReadout, dite_eq_right]
    rintro ⟨u, hu⟩
    have had (v : Ulam) (hv : v ∈ bornLabels α x b y ζ t) : u.val = v := by
      by_contra hne
      apply cellBirthAddress_not_prefix u.property hv hne
      rw [hu]
      exact List.nil_prefix
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hl
    have hv' : v ∈ bornLabels α x b y ζ t := Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
    exact H v hv ((had v hv').symm.trans (had [] hroot))

end GrowthFragmentationMartingales.T68R
