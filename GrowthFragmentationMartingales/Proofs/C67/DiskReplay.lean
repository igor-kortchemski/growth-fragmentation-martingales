/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.History
public import GrowthFragmentationMartingales.Proofs.ExistsExhaustiveAlgorithm
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeeling

@[expose] public section

open Set PlanarMapsGrowthFragmentations WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.C67

open P63 PeelingD2

private theorem imageState_eq_of_isIso {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s) :
    imageState f e = s := by
  apply state_ext hf.holes.symm
  ext F
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact hf.bijOn.mapsTo hd
  · intro hF
    have hrep : u.leftFace F.out = F := Quotient.out_eq F
    have hd : F.out ∈ s.sides := by
      change u.leftFace F.out ∈ s.faces
      rwa [hrep]
    obtain ⟨d, hde, hdf⟩ := hf.bijOn.surjOn hd
    exact ⟨d, hde, (congrArg u.leftFace hdf).trans hrep⟩

/-- Two isomorphic explored states at possibly different times have the same
state on the second map at those two times. -/
theorem disk_explore_eq_of_cross_same (A : EdgePeelingAlgorithm)
    {m u : BMap} [Finite m.Dart] {n k : ℕ}
    (h : (A.explore m n).Same (A.explore u k)) :
    A.explore u n = A.explore u k := by
  obtain ⟨f, hf⟩ := h
  rw [replay_image A (perimeter_pos m) (sideEmbedding_of_isIso hf) n le_rfl]
  exact imageState_eq_of_isIso hf

private theorem disk_next_none_of_repeat (A : EdgePeelingAlgorithm) {m : BMap}
    [Finite m.Dart] {i j : ℕ} (hij : i < j) (h : A.explore m j = A.explore m i) :
    A.next m (A.explore m i) = none := by
  cases hd : A.next m (A.explore m i) with
  | none => rfl
  | some d =>
    have hm := A.mem_hole _ _ _ hd
    have hg : IsGlued (A.explore m (i + 1)) (m.edge d) := by
      rw [EdgePeelingAlgorithm.explore, hd]
      exact (frontier_of_reachable (perimeter_pos m) (explore_reachable A m i)).peeled_glued hm
    have hg' := explore_isGlued_mono (perimeter_pos m) A hij (m.edge d) hg
    rw [h] at hg'
    obtain ⟨c, hc, hdc⟩ := hm
    exact (hg'.2.2 (by simpa only [m.edge_edge] using List.mem_flatten.mpr ⟨c, hc, hdc⟩)).elim

/-- A state-aware peeling procedure whose memory is updated using the old
and new ordered hole lengths. The memory can follow just one descendant
while other holes stay on the frontier. -/
structure DiskPeelingPolicy (σ : Type*) where
  initial : σ
  choose : σ → List ℕ → Option StatefulPeeling.Position
  update : σ → List ℕ → List ℕ → σ

namespace DiskPeelingPolicy

variable {σ : Type*} (P : DiskPeelingPolicy σ)

noncomputable def selected {m : BMap} (e : WithHoles m.toRootedMap) (s : σ) : Option m.Dart :=
  ((P.choose s (e.holes.map List.length)).bind (StatefulPeeling.atPosition e)).map Prod.snd

theorem selected_mem {m : BMap} {e : WithHoles m.toRootedMap} {s : σ} {d : m.Dart}
    (hd : P.selected e s = some d) : ∃ c ∈ e.holes, d ∈ c := by
  obtain ⟨⟨c, a⟩, hca, he⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨pos, _, hp⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨hc, ha⟩ := StatefulPeeling.atPosition_mem hp
  exact ⟨c, hc, he ▸ ha⟩

theorem selected_iso {m u : BMap} {e : WithHoles m.toRootedMap}
    {f : m.Dart → u.Dart} {E : WithHoles u.toRootedMap} (h : IsIso f e E) (s : σ) :
    P.selected E s = (P.selected e s).map (across f) := by
  unfold selected
  rw [← same_perimeters ⟨f, h⟩]
  cases P.choose s (e.holes.map List.length) with
  | none => rfl
  | some pos =>
    simp only [Option.bind_some, StatefulPeeling.atPosition_iso h]
    cases StatefulPeeling.atPosition e pos <;> rfl

noncomputable def run (m : BMap) : ℕ → WithHoles m.toRootedMap × σ
  | 0 => (WithHoles.start m.toRootedMap, P.initial)
  | n + 1 =>
    let r := run m n
    match P.selected r.1 r.2 with
    | none => r
    | some d =>
      let S := edgePeel r.1 d
      (S, P.update r.2 (r.1.holes.map List.length) (S.holes.map List.length))

theorem run_succ_none {m : BMap} {n : ℕ} (h : P.selected (P.run m n).1 (P.run m n).2 = none) :
    P.run m (n + 1) = P.run m n := by
  rw [run, h]

theorem run_succ_some {m : BMap} {n : ℕ} {d : m.Dart}
    (h : P.selected (P.run m n).1 (P.run m n).2 = some d) :
    P.run m (n + 1) = (edgePeel (P.run m n).1 d,
      P.update (P.run m n).2 ((P.run m n).1.holes.map List.length)
        ((edgePeel (P.run m n).1 d).holes.map List.length)) := by
  rw [run, h]

theorem run_reachable (m : BMap) (n : ℕ) : EdgeReachable (P.run m n).1 := by
  induction n with
  | zero => exact EdgeReachable.start
  | succ n ih =>
    cases h : P.selected (P.run m n).1 (P.run m n).2 with
    | none => rw [P.run_succ_none h]; exact ih
    | some d => rw [P.run_succ_some h]; exact EdgeReachable.peel _ _ ih (P.selected_mem h)

private theorem run_eq_of_stop {m : BMap} {i j : ℕ} (hij : i ≤ j)
    (hi : P.selected (P.run m i).1 (P.run m i).2 = none) : P.run m j = P.run m i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [P.run_succ_none (by rwa [ih]), ih]

/-- The stateful memory at time n is recovered from the exposed history
through time n. -/
theorem memory_eq_of_history {m u : BMap} {n : ℕ}
    (h : ∀ i ≤ n, (P.run m i).1.Same (P.run u i).1) :
    (P.run m n).2 = (P.run u n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem := ih fun i hi => h i (hi.trans (Nat.le_succ n))
    obtain ⟨f, hf⟩ := h n (Nat.le_succ n)
    have hnext := P.selected_iso hf (P.run m n).2
    conv_lhs at hnext => rw [hmem]
    cases hm : P.selected (P.run m n).1 (P.run m n).2 with
    | none =>
      rw [hm, Option.map_none] at hnext
      rw [P.run_succ_none hm, P.run_succ_none hnext, hmem]
    | some d =>
      rw [hm, Option.map_some] at hnext
      have hlen := same_perimeters (h (n + 1) le_rfl)
      rw [P.run_succ_some hm, P.run_succ_some hnext] at hlen ⊢
      rw [hmem, same_perimeters ⟨f, hf⟩, hlen]

abbrev FiniteDisk := {m : BMap // Finite m.Dart}

private theorem same_target {m u v : BMap} {e : WithHoles m.toRootedMap}
    {E : WithHoles u.toRootedMap} {F : WithHoles v.toRootedMap} {f : u.Dart → v.Dart}
    (he : EdgeReachable e) (hE : EdgeReachable E) (hF : EdgeReachable F) (hf : IsIso f E F) :
    e.Same E ↔ e.Same F := by
  let hv := valid_of_edgeReachable (perimeter_pos m) he
  let hvE := valid_of_edgeReachable (perimeter_pos u) hE
  let hvF := valid_of_edgeReachable (perimeter_pos v) hF
  exact ⟨fun h => same_trans hv h ⟨f, hf⟩,
    fun h => same_trans hv h (same_symm hvE hvF ⟨f, hf⟩)⟩

private noncomputable def memoryAt (A : EdgePeelingAlgorithm) (n : ℕ) {m : BMap}
    (e : WithHoles m.toRootedMap) : Option σ :=
  if h : ∃ U : FiniteDisk, (A.explore U.val n).Same e then
    some (P.run h.choose.val n).2 else none

private noncomputable def extendReplay (A : EdgePeelingAlgorithm) (n : ℕ) :
    EdgePeelingAlgorithm where
  next m e := match P.memoryAt A n e with
    | some s => P.selected e s
    | none => A.next m e
  mem_hole := by
    intro m e d hd
    change (match P.memoryAt A n e with
      | some s => P.selected e s
      | none => A.next m e) = some d at hd
    split at hd
    · exact P.selected_mem hd
    · exact A.mem_hole m e d hd
  next_eq := by
    intro m u e E f he hE hf
    let choose (S : FiniteDisk → Prop) : Option σ :=
      if h : ∃ v, S v then some (P.run h.choose.val n).2 else none
    have hh : P.memoryAt A n e = P.memoryAt A n E := by
      change choose _ = choose _
      congr 1
      funext v
      exact propext (same_target (explore_reachable A v.val n) he hE hf)
    change (match P.memoryAt A n E with
      | some s => P.selected E s
      | none => A.next u E) = (match P.memoryAt A n e with
      | some s => P.selected e s
      | none => A.next m e).map (across f)
    rw [← hh]
    cases P.memoryAt A n e with
    | none => exact A.next_eq m u e E f he hE hf
    | some s => exact P.selected_iso hf s

private theorem memory_eq_of_cross_same (A : EdgePeelingAlgorithm) (N : ℕ)
    (hrun : ∀ (m : FiniteDisk) n, n ≤ N → A.explore m.val n = (P.run m.val n).1)
    (hnext : ∀ (m : FiniteDisk) n, n < N → A.next m.val (A.explore m.val n) =
      P.selected (P.run m.val n).1 (P.run m.val n).2)
    (m u : FiniteDisk) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N)
    (he : (A.explore m.val i).Same (A.explore u.val j)) :
    (P.run m.val i).2 = (P.run u.val j).2 := by
  let := m.property
  let := u.property
  have heq : A.explore u.val i = A.explore u.val j := disk_explore_eq_of_cross_same A he
  have hsame : (A.explore m.val i).Same (A.explore u.val i) := heq ▸ he
  have hmem : (P.run m.val i).2 = (P.run u.val i).2 := by
    apply P.memory_eq_of_history
    intro k hk
    simpa only [hrun m k (hk.trans (hi.trans hj)), hrun u k (hk.trans (hi.trans hj))]
      using P64.explore_same_of_le A hk hsame
  rcases hi.eq_or_lt with rfl | hl
  · exact hmem
  · have hs := disk_next_none_of_repeat A hl heq.symm
    rw [hnext u i (hl.trans_le hj)] at hs
    rw [P.run_eq_of_stop hi hs]
    exact hmem

private theorem extendReplay_next (A : EdgePeelingAlgorithm) (n : ℕ)
    (hrun : ∀ (m : FiniteDisk) j, j ≤ n → A.explore m.val j = (P.run m.val j).1)
    (hnext : ∀ (m : FiniteDisk) j, j < n → A.next m.val (A.explore m.val j) =
      P.selected (P.run m.val j).1 (P.run m.val j).2)
    (m : FiniteDisk) (j : ℕ) (hj : j ≤ n) :
    (P.extendReplay A n).next m.val (A.explore m.val j) =
      P.selected (P.run m.val j).1 (P.run m.val j).2 := by
  change (match P.memoryAt A n (A.explore m.val j) with
    | some s => P.selected (A.explore m.val j) s
    | none => A.next m.val (A.explore m.val j)) = _
  unfold memoryAt
  split_ifs with h
  · let u := h.choose
    have hu := h.choose_spec
    have hh := same_symm (valid_of_edgeReachable (perimeter_pos u.val) (explore_reachable A u.val n))
      (valid_of_edgeReachable (perimeter_pos m.val) (explore_reachable A m.val j)) hu
    have hm := P.memory_eq_of_cross_same A n hrun hnext m u hj le_rfl hh
    rw [← hm, hrun m j hj]
  · have hj' : j < n := by
      by_contra! hge
      have hh := le_antisymm hj hge
      subst j
      exact h ⟨m, same_refl _⟩
    exact hnext m j hj'

/-- On finite disks an ordinary algorithm can recover a policy through any
fixed horizon. The underlying choices agree before that horizon. -/
theorem exists_algorithm_replay (N : ℕ) :
    ∃ A : EdgePeelingAlgorithm,
      (∀ (m : FiniteDisk) j, j ≤ N → A.explore m.val j = (P.run m.val j).1) ∧
      ∀ (m : FiniteDisk) j, j < N → A.next m.val (A.explore m.val j) =
        P.selected (P.run m.val j).1 (P.run m.val j).2 := by
  induction N with
  | zero =>
    obtain ⟨A, _⟩ := existsExhaustiveAlgorithm_proof
    refine ⟨A, ?_, ?_⟩
    · intro m j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      rfl
    · intro _ _ hj
      omega
  | succ N ih =>
    obtain ⟨A, hrun, hnext⟩ := ih
    let B := P.extendReplay A N
    have he (m : FiniteDisk) (j : ℕ) (hj : j ≤ N + 1) :
        B.explore m.val j = (P.run m.val j).1 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hj' : j ≤ N := by omega
        have hprev : B.explore m.val j = A.explore m.val j :=
          (ih (by omega)).trans (hrun m j hj').symm
        have hh := P.extendReplay_next A N hrun hnext m j hj'
        have hnB : B.next m.val (B.explore m.val j) =
            P.selected (P.run m.val j).1 (P.run m.val j).2 := hprev.symm ▸ hh
        rw [EdgePeelingAlgorithm.explore, hnB]
        cases hs : P.selected (P.run m.val j).1 (P.run m.val j).2 with
        | none =>
          rw [P.run_succ_none hs]
          exact ih (by omega)
        | some d =>
          rw [P.run_succ_some hs]
          rw [ih (by omega)]
    refine ⟨B, he, fun m j hj => ?_⟩
    have hj' : j ≤ N := by omega
    conv_lhs => rw [he m j (by omega), ← hrun m j hj']
    exact P.extendReplay_next A N hrun hnext m j hj'

private noncomputable def recoveredMemory {m : BMap} (e : WithHoles m.toRootedMap) : Option σ :=
  if h : ∃ v : FiniteDisk × ℕ, (P.run v.1.val v.2).1.Same e then
    some (P.run h.choose.1.val h.choose.2).2 else none

private theorem recoveredMemory_run (m : FiniteDisk) (n : ℕ) :
    P.recoveredMemory (P.run m.val n).1 = some (P.run m.val n).2 := by
  let h : ∃ v : FiniteDisk × ℕ, (P.run v.1.val v.2).1.Same (P.run m.val n).1 :=
    ⟨(m, n), same_refl _⟩
  rw [recoveredMemory, dite_eq_left h]
  let u := h.choose.1
  let j := h.choose.2
  have he : (P.run u.val j).1.Same (P.run m.val n).1 := h.choose_spec
  let N := max j n + 1
  obtain ⟨A, hrun, hnext⟩ := P.exists_algorithm_replay N
  have hj : j ≤ N := (le_max_left _ _).trans (Nat.le_succ _)
  have hn : n ≤ N := (le_max_right _ _).trans (Nat.le_succ _)
  rw [← hrun u j hj, ← hrun m n hn] at he
  congr 1
  rcases le_total j n with hle | hle
  · exact P.memory_eq_of_cross_same A N hrun hnext u m hle hn he
  · have hh := same_symm (valid_of_edgeReachable (perimeter_pos u.val) (explore_reachable A u.val j))
      (valid_of_edgeReachable (perimeter_pos m.val) (explore_reachable A m.val n)) he
    exact (P.memory_eq_of_cross_same A N hrun hnext m u hle hj hh).symm

/-- An ordinary peeling algorithm replays all finite-map runs of the policy,
with arbitrary exhaustive behaviour on states outside these histories.
It is exhaustive if the policy never stops on a nonempty frontier. -/
theorem exists_algorithm_replay_all :
    ∃ A : EdgePeelingAlgorithm,
      (∀ (m : FiniteDisk) n, A.explore m.val n = (P.run m.val n).1) ∧
      (∀ (m : FiniteDisk) n, A.next m.val (A.explore m.val n) =
        P.selected (P.run m.val n).1 (P.run m.val n).2) ∧
      ((∀ (m : FiniteDisk) n, (P.run m.val n).1.holes ≠ [] →
          P.selected (P.run m.val n).1 (P.run m.val n).2 ≠ none) → A.IsExhaustive) := by
  obtain ⟨B, hB⟩ := existsExhaustiveAlgorithm_proof
  let A : EdgePeelingAlgorithm :=
    { next := fun m e => match P.recoveredMemory e with
        | some s => P.selected e s
        | none => B.next m e
      mem_hole := by
        intro m e d hd
        split at hd
        · exact P.selected_mem hd
        · exact B.mem_hole m e d hd
      next_eq := by
        intro m u e E f he hE hf
        let choose (S : (FiniteDisk × ℕ) → Prop) : Option σ :=
          if h : ∃ v, S v then some (P.run h.choose.1.val h.choose.2).2 else none
        have hh : P.recoveredMemory e = P.recoveredMemory E := by
          change choose _ = choose _
          congr 1
          funext v
          exact propext (same_target (P.run_reachable v.1.val v.2) he hE hf)
        rw [← hh]
        cases P.recoveredMemory e with
        | none => exact B.next_eq m u e E f he hE hf
        | some s => exact P.selected_iso hf s }
  have hstep (m : FiniteDisk) (n : ℕ) :
      A.next m.val (P.run m.val n).1 = P.selected (P.run m.val n).1 (P.run m.val n).2 := by
    change (match P.recoveredMemory (P.run m.val n).1 with
      | some s => P.selected (P.run m.val n).1 s
      | none => B.next m.val (P.run m.val n).1) = _
    rw [P.recoveredMemory_run m n]
  have hrun (m : FiniteDisk) (n : ℕ) : A.explore m.val n = (P.run m.val n).1 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [EdgePeelingAlgorithm.explore, ih, hstep]
      rw [run]
      cases P.selected (P.run m.val k).1 (P.run m.val k).2 <;> rfl
  refine ⟨A, hrun, fun m n => (congrArg (A.next m.val) (hrun m n)).trans (hstep m n), ?_⟩
  intro hp m e he hholes
  change (match P.recoveredMemory e with
      | some s => P.selected e s
      | none => B.next m e) ≠ none
  unfold recoveredMemory
  split_ifs with h
  · obtain ⟨f, hf⟩ := h.choose_spec
    change P.selected e (P.run h.choose.1.val h.choose.2).2 ≠ none
    rw [P.selected_iso hf]
    intro hn
    apply hp h.choose.1 h.choose.2 _ (Option.map_eq_none_iff.mp hn)
    intro heq
    apply hholes
    rw [hf.holes, heq, List.map_nil]
  · exact hB m e he hholes

end DiskPeelingPolicy
end GrowthFragmentationMartingales.C67
