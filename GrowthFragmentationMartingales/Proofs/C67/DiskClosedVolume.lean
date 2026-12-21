/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ClosedVolume
public import GrowthFragmentationMartingales.Proofs.C67.DiskStopped
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeDrift

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

open InfBoltzmann

/-- At time N the disk volume bounds the joint volume of the frozen fillings
of the actual largest-only exploration. Its disjoint fibres are the state
events of the algorithm that replays this stopped exploration. -/
theorem disk_closed_filling_mixture_le {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (ℓ N : ℕ) {g : ℕ → ℝ≥0∞} (hg : Monotone g) :
    ∃ (A : EdgePeelingAlgorithm)
      (hReplay : ∀ (m : DiskPeelingPolicy.FiniteDisk) n,
        A.explore m.val n = ((diskLargestPolicy false).run m.val n).1),
      let I := History A N ℓ
      let m (i : I) := historyMap i
      let e (i : I) := A.explore (m i) N
      let L (i : I) (j : Fin (e i).holes.length) := (e i).holes[j].length / 2
      let J (i : I) : Finset (Fin (e i).holes.length) :=
        Finset.univ.filter (fun j => ((diskLargestPolicy false).run (m i) N).2 ≠ some j.val)
      (∑' i : I, boltzmannLaw q ℓ i.val * ∑' y : P63.FillingTuple (m := m i) A N,
        g (∑ j ∈ J i, Nat.card (Quotient.out (y j).val).Vertex) *
          ∏ j, ((Quotient.out (y j).val).weight q / partWfull q (L i j))) ≤
        ∫⁻ u, g (Nat.card u.Vertex) ∂boltzmannLaw q ℓ := by
  classical
  obtain ⟨A, hA, _, _⟩ := (diskLargestPolicy false).exists_algorithm_replay_all
  refine ⟨A, hA, ?_⟩
  intro I m e L J
  have he (i : I) : {u | (e i).Same (A.explore u N)} = i.val :=
    congrArg Subtype.val (finiteHistory_historyMap i)
  have hd : ∀ ⦃i j : I⦄, i ≠ j →
      Disjoint {u | (e i).Same (A.explore u N)} {u | (e j).Same (A.explore u N)} := by
    intro i j hij
    rw [he i, he j]
    exact history_pairwise_disjoint A N ℓ hij
  have hh := mixture_selected_filling_volume_le hq A ℓ (fun _ : I => N) m
    (fun i => historyMap_perimeter i) hg J hd
  refine le_trans (le_of_eq ?_) hh
  apply tsum_congr
  intro i
  rw [← he i]

end GrowthFragmentationMartingales.C67
