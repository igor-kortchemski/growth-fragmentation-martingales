/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P61.MapWeights
public import GrowthFragmentationMartingales.Proofs.P61.Reduction
public import GrowthFragmentationMartingales.Proofs.P61.MobileWeights
public import GrowthFragmentationMartingales.Proofs.P61.Enumeration

/-!
# Proposition 6.1 (`prop:equivtaille`)

## Proof plan

Here
`forestLeafMass μ ℓ j : ℝ≥0∞` is the mass of total leaf count `j` in an
ordered forest of `ℓ` independent BGW trees. In the planned signatures,
`μ := mobileOffspring q γ hq`, `Z := 1 / (4 * γ)`, and `a := θ + 1 / 2`.

1. Transport the finite pointed quotients and face weights to BGW's rotation
   systems. At fixed edge count, mark a face of half-degree `ℓ` on an
   unrestricted rooted pointed map. Reroot on the marked face and retain the
   old root dart. The finite-map transport, the point fibres and root
   exchange establish the factors `2 * E` and `2 * ℓ` in
   `markedFace_doubleCount`. On the mobile side `bdgjs_markedFaceSum`
   transports the marked sum on each BGW cell to internal vertices, and
   `sum_markedTreeWeight` counts the marked degree words by a forest cycle
   lemma. The project-owned adaptation of the BGW bijection exposes the
   raw vertex-count computation, the outdegree equations and the shape
   projection. The lemmas `sum_faces_mobile` and `sum_labelled_mobile_marks`
   transport the physical vertex-count cells and sum independently over
   the bridge choices and their sign. The resulting `markedMobileCounting`
   retains the bridge factor at the mark even for `q ℓ = 0`.
   The coefficient is `pointedCoeff`:

   `pointedCoeff (hq : IsWeightClass q c γ θ) (hℓ : 0 < ℓ) (j : ℕ) :
     ((j + 1 : ℕ) : ℝ≥0∞) * partW q ℓ (j + 1) =
       (Nat.choose (2 * ℓ) ℓ : ℝ≥0∞) * ENNReal.ofReal Z ^ ℓ *
         forestLeafMass μ ℓ j`

   Use the marker on an occurrence of the outer-face factor before taking
   weights, so the argument also applies when `q ℓ = 0`.

2. Normalize the mobile offspring law using P10. Its leaf mass is `1 / Z`
   and its mean is one. The total forest leaf mass is one by extinction.
   Prove the recursion for the leaf generating function. For `R(g) := Z * E[g ^ leaves]`, the target is
   `R g = g + ∑' k : ℕ, C (k + 1) * (q (k + 1) : ℝ) * R g ^ (k + 1)`
   for `0 ≤ g ∧ g ≤ 1`. Here `C k = Nat.choose (2 * k - 1) k`.
   Total forest mass one in step 1 gives `eq:egalbullet`:

   `pointedTotal (hq : IsWeightClass q c γ θ) (hℓ : 0 < ℓ) :
     partWpt q ℓ = ENNReal.ofReal (hDown ℓ * γ ^ (-(ℓ : ℤ)))`

   `pointedTotal` is proved using `pointedTotal_of_pointedCoeff`. The same
   coefficients give `eq:g`, with the extra factor `g` for the distinguished
   vertex. For `G(g) := ∑' j, forestLeafMass μ 1 j * g ^ j`, the target is:

   `pointedSeries (hq : IsWeightClass q c γ θ) (hℓ : 0 < ℓ) {g : ℝ≥0∞}
       (hg : g ≤ 1) :
     (∑' n : ℕ, (n : ℝ≥0∞) * partW q ℓ n * g ^ n) =
       g * G g ^ ℓ * partWpt q ℓ`

3. Derive `μ k ∼ (2 * c / √Real.pi) * k ^ (-(a + 1))`
   on real-valued masses using the binomial asymptotic. Show that the
   leaf-time increment law has span one from the eventual positivity of
   these atoms. Identify the stable scale for the leaf-time law, whose Laplace
   coefficient is `A := c * Real.Gamma (-a) / (2 * γ * √Real.pi)` after division
   by the leaf mass. Apply BGW's `zetaA_forest_blockLaw` and the stable local
   limit at the fixed forest passage level to prove:

   `forestLeafMass_equivalent (hq : IsWeightClass q c γ θ) (hℓ : 0 < ℓ) :
     (fun j : ℕ => (forestLeafMass μ ℓ j).toReal) ~[atTop]
       fun j => (ℓ : ℝ) * A ^ (-(1 / a)) / |Real.Gamma (-(1 / a))| *
         (j : ℝ) ^ (-(1 + 1 / a))`

   This estimate and the stable norming with its multiplicative constant are proved.

4. Use step 1, remove the vertex bias, shift by one, and use Gamma
   reflection and `hUp ℓ = 2 * ℓ * hDown ℓ` to prove
   `proposition6_1_proof : Proposition6_1`. The reduction
   `proposition6_1_of_pointedCoeff` applies to the coefficient in step 1.

5. For the companion `eq:asymptowl`, integrate the pointed generating
   function divided by `g` on `[0,1]`. Substitute `x = R(g)/Z` and use the
   expansion of `F'(x)` at 1 in the resulting beta integrals:

   `unpointedPerimeterEquivalent (hq : IsWeightClass q c γ θ) :
     (fun ℓ : ℕ => (partWfull q ℓ).toReal) ~[atTop]
       fun ℓ => c / (2 * Real.cos (Real.pi * (θ + 1))) *
         γ ^ (-((ℓ : ℝ) + 1)) * (ℓ : ℝ) ^ (-θ - 1)`
-/

public section

namespace GrowthFragmentationMartingales

/-- Proposition 6.1 (`prop:equivtaille`). -/
theorem proposition6_1_proof : Proposition6_1 :=
  P61.proposition6_1_of_markedMobileCounting P61.markedMobileCounting

end GrowthFragmentationMartingales
