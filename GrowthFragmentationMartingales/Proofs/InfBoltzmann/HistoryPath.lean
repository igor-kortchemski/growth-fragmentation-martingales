/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.HistoryNormalization
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WindowReduction

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

/-- A sequence of compatible finite exploration histories. -/
abbrev HistoryPath (A : EdgePeelingAlgorithm) (ℓ : ℕ) :=
  {x : ∀ n, History A n ℓ // ∀ n, historyParent A n ℓ (x (n + 1)) = x n}

scoped instance (A : EdgePeelingAlgorithm) (n ℓ : ℕ) : MeasurableSpace (History A n ℓ) := ⊤
scoped instance (A : EdgePeelingAlgorithm) (n ℓ : ℕ) : DiscreteMeasurableSpace (History A n ℓ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The projective law on coherent exploration histories has the
size-conditioned limits as its marginal probabilities. -/
theorem exists_history_path_law {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ ν : Measure (HistoryPath A ℓ), IsProbabilityMeasure ν ∧ ∀ n e,
      Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e})) := by
  obtain ⟨p, hp, hlim⟩ := exists_normalized_history_limits hq A hℓ
  let (n : ℕ) : Nonempty (History A n ℓ) := by
    by_contra hn
    let : IsEmpty (History A n ℓ) := not_nonempty_iff.mp hn
    exact zero_ne_one ((tsum_empty (f := p n)).symm.trans (hp n))
  have hc (n : ℕ) (e : History A n ℓ) :
      p n e = ∑' f, {f | historyParent A n ℓ f = e}.indicator (p (n + 1)) f := by
    rw [← tsum_subtype]
    exact history_limits_compatible (p n) (p (n + 1)) (hp (n + 1)) (hlim n) (hlim (n + 1)) e
  obtain ⟨ν, hν, hm⟩ := exists_measure_of_consistent (historyParent A · ℓ) p hp hc
  exact ⟨ν, hν, fun n e => hm n e ▸ hlim n e⟩

end GrowthFragmentationMartingales.InfBoltzmann
