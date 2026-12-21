/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P64.Termination
public import GrowthFragmentationMartingales.Proofs.P64.Volume
public import GrowthFragmentationMartingales.Proofs.P64.History
public import GrowthFragmentationMartingales.Proofs.P64.LocalReplay
public import GrowthFragmentationMartingales.Proofs.P64.Limit
public import GrowthFragmentationMartingales.Proofs.P64.Area
public import GrowthFragmentationMartingales.Proofs.P64.Adapted
public import GrowthFragmentationMartingales.Proofs.P64.Transforms
public import GrowthFragmentationMartingales.Proofs.P64.TransformLimit
public import GrowthFragmentationMartingales.Proofs.P64.CycleReduction
public import GrowthFragmentationMartingales.Proofs.P64.StepGeometry
public import GrowthFragmentationMartingales.Proofs.P64.FibreVolume
public import GrowthFragmentationMartingales.Proofs.P64.TransformError
public import GrowthFragmentationMartingales.Proofs.P64.CycleKernel
public import GrowthFragmentationMartingales.Proofs.P64.CycleLimit
public import GrowthFragmentationMartingales.Proofs.P64.CycleBound
public import GrowthFragmentationMartingales.Proofs.P64.Cycle

/-!
# Proposition 6.4 (`prop:martingales`)

1. Prove `exists_explore_holes_nil (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
   (m : BMap) [Finite m.Dart] : ∃ n, (A.explore m n).holes = []` by injecting active
   steps into the darts newly glued at those steps. Deduce eventual vanishing and use
   `ae_finiteDart_boltzmannLaw` to obtain the almost-sure limit.
2. Prove the volume formula
   `Integrable (fun m : BMap => (Nat.card m.Vertex : ℝ)) (boltzmannLaw q ℓ)`
   and the identity on measurable `S`
   `∫⁻ m in S, (Nat.card m.Vertex : ℝ≥0∞) ∂boltzmannLaw q ℓ =
      ENNReal.ofReal (fDown q γ ℓ) * pointedBoltzmannLaw q ℓ {p | p.map ∈ S}`.
3. The finite-reference replay gives `measurableSet_filtration_explore`.
   On an arbitrary bipartite map, `explore_ball_replay` transports every step
   through a ball containing the explored sides and their edge neighbors.
   State isomorphisms preserve the ordered hole half-perimeters and internal
   vertex count. Together these give `stronglyAdapted_cycleMart` and
   `stronglyAdapted_areaMart`.
4. The volume integral on each positive-mass state event is given by
   `eq:peellaw1`. The resulting `ae_areaMart_eq_condExp` gives the tower
   identity, and strong adaptation gives `martingale_areaMart`.
5. For the finite-law proof of the cycle identity, put `V u := Nat.card u.Vertex`.
   For a generating-function parameter `s < 1`, the filling equivalence
   and the pointed coefficients give a prediction `markedVolumePred hq A n s`
   for the integral of `u ↦ (V u : ℝ≥0∞) * s ^ V u` on filtration events.
   The marked factor of a filling of perimeter `2 * k` is
   `ENNReal.ofReal (fDown q γ k) * (s * t ^ k)`, where `t` is the mobile leaf
   transform. Subtract the marked prediction from the area prediction and
   divide by `1 - t`. The integral over an event known at time `n` is
   independent of whether the prediction is evaluated at `n` or `n + 1`,
   by `setLIntegral_marked_deficit_eq`.
6. The critical offspring recursion gives `(1 - s) / (1 - t) → 0`.
   For a fixed profile, `tendsto_marked_transform_deficit` gives the limit
   `∑ i, (L i : ℝ) * fDown q γ (L i)`, half the cycle value by
   `P61.hUp_eq_two_mul_hDown`. To pass to the integral over a time-`n`
   state event, use the geometric-sum leading term, which increases to
   the limit as `s ↑ 1`, and the bound `marked_transform_error`. After one
   step, at most two vertices become internal and at most one hole exceeds
   the old perimeter bound. Use these bounds and `sum_cross_means_le` to
   majorize the error by a constant depending on the initial state times
   the integrable area at time `n + 1`, multiplied by `(1 - s) / (1 - t)`.
7. The limit in the preceding step supplies the fibre integrals required by
   `martingale_cycleMart_of_explore_integrals`. Then combine the cycle
   martingale identity with `not_uniformIntegrable_cycleMart_of_martingale`
   and the already established area and termination clauses.
-/

public section

namespace GrowthFragmentationMartingales

/-- Proposition 6.4 (`prop:martingales`). -/
theorem proposition6_4_proof : Proposition6_4 := by
  intro q c γ θ hq A ℓ hℓ
  have hM := P64.martingale_cycleMart hq hℓ A
  exact ⟨P64.cycleMart_nonneg A hq, hM, P64.areaMart_nonneg A hq,
    P64.martingale_areaMart hq hℓ A, P64.integrable_card_vertex hq hℓ,
    fun n => P64.ae_areaMart_eq_condExp hq hℓ A n,
    fun hA => ⟨P64.ae_cycleMart_tendsto_zero A hA q γ ℓ,
      P64.not_uniformIntegrable_cycleMart_of_martingale hq hℓ A hA hM⟩⟩

end GrowthFragmentationMartingales
