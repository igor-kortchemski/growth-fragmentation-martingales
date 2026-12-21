/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
import GrowthFragmentationMartingales.Proofs.P63.ReplayBase

/-!
# Proof of `ExistsExhaustiveAlgorithm`

The ordered hole boundaries give a deterministic choice of a dart to peel.
-/

public section

open Function PlanarMapsGrowthFragmentations
open scoped Classical

namespace GrowthFragmentationMartingales

private theorem reachable_holes_nonempty {m : BMap} {e : WithHoles m.toRootedMap}
    (he : EdgeReachable e) : ∀ c ∈ e.holes, c ≠ [] := by
  induction he with
  | start =>
    intro c hc
    change c ∈ [m.boundary] at hc
    rw [List.mem_singleton.mp hc, RootedMap.boundary]
    exact fun h => (P63.perimeter_pos m).ne' (List.iterate_eq_nil.mp h)
  | peel e d _ _ ih =>
    intro c hc
    change c ∈ e.holes.flatMap
      (fun q => if d ∈ q then peelHole e.faces d (WithHoles.after d q) else [q]) at hc
    obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
    by_cases hd : d ∈ q
    · rw [ite_eq_left hd, peelHole] at hc
      by_cases hf : m.leftFace d ∈ e.faces
      · rw [ite_eq_left hf] at hc
        exact of_decide_eq_true (List.mem_filter.mp hc).2
      · rw [ite_eq_right hf] at hc
        rw [List.mem_singleton.mp hc]
        obtain ⟨n, hn, _⟩ := P63.exists_face_pow (m := m) (d := d) rfl
        obtain ⟨k, hk⟩ := m.even_degree d
        have hlength : 0 < minimalPeriod m.face d - 1 := by omega
        simp [Nat.ne_of_gt hlength]
    · rw [ite_eq_right hd] at hc
      exact (List.mem_singleton.mp hc).symm ▸ ih q hq

/-- An exhaustive algorithm peels the first dart of the first remaining hole. -/
theorem existsExhaustiveAlgorithm_proof : ExistsExhaustiveAlgorithm := by
  let A : EdgePeelingAlgorithm :=
    { next := fun _ e => e.holes.flatten.head?
      mem_hole := fun _ _ _ hd => List.mem_flatten.mp (List.mem_of_head? hd)
      next_eq := by
        intro m m' e e' f _ _ hf
        rw [hf.holes, ← List.map_flatten, List.head?_map] }
  refine ⟨A, fun m e he hholes hstop => ?_⟩
  have hflat : e.holes.flatten = [] := List.head?_eq_none_iff.mp hstop
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil e.holes hholes
  exact reachable_holes_nonempty he c hc (List.flatten_eq_nil_iff.mp hflat c hc)

end GrowthFragmentationMartingales
