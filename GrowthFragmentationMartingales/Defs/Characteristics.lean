/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.EReal.Basic

/-!
# Characteristics of a cell process, the exponents `Ψ` and `κ`, and their roots

Section 2.1 of the paper. A quadruple `(σ², b, Λ, k)` determines the Laplace exponent `Ψ` of a
real Lévy process `ξ` killed at rate `k`, and the cumulant function `κ`.

**Convention.** We use the convention of the footnote to `eqpsi`: `Λ` only needs a positive
exponential moment `∫_{y > 1} e^{r y} Λ(dy) < ∞` for some `r > 0`, and the compensating term
`q (1 - e^y)` of `eqpsi` is cut off at `y > 1`:
`Ψ(q) = -k + σ² q² / 2 + b q + ∫ (e^{q y} - 1 + q (1 - e^y) 𝟙_{y ≤ 1}) Λ(dy)`.
Under the stronger assumption `∫_{y > 1} e^y Λ(dy) < ∞` of the paper this is `eqpsi` with the drift
`b` replaced by `b - ∫_{y > 1} (1 - e^y) Λ(dy)`.

`Ψ` and `κ` take values in `(-∞, ∞]`, encoded in `EReal`. For `q ≥ 0`, the integral over `y ≤ 1` is
finite (its integrand is `O(y²)` near `0` and bounded below `-1`), and the integral over `y > 1` has
a nonnegative integrand, which is integrated in `ℝ≥0∞`. The value at `q < 0` has no meaning.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The characteristics `(σ², b, Λ, k)` of a possibly killed real Lévy process: a Gaussian
coefficient `σ² ≥ 0`, a drift `b`, a Lévy measure `Λ` with no atom at `0`,
`∫ (1 ∧ y²) Λ(dy) < ∞` and `∫_{y > 1} e^{r y} Λ(dy) < ∞` for some `r > 0`, and a killing rate
`k ≥ 0`. -/
structure Characteristics where
  /-- The Gaussian coefficient `σ²`. -/
  sigmaSq : ℝ≥0
  /-- The drift `b`, in the cut-off convention. -/
  drift : ℝ
  /-- The Lévy measure `Λ`. -/
  levy : Measure ℝ
  /-- The killing rate `k`. -/
  killing : ℝ≥0
  levy_zero : levy {0} = 0
  lintegral_min_sq_lt_top : ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂levy < ∞
  exists_exp_moment : ∃ r > (0 : ℝ), ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂levy < ∞

namespace Characteristics

variable (c : Characteristics)

/-- `Ψ(q) = -k + σ² q² / 2 + b q + ∫ (e^{q y} - 1 + q (1 - e^y) 𝟙_{y ≤ 1}) Λ(dy)`, in `(-∞, ∞]`
for `q ≥ 0`. -/
noncomputable def Psi (q : ℝ) : EReal :=
  ((-(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      ∫ y in Iic 1, (Real.exp (q * y) - 1 + q * (1 - Real.exp y)) ∂c.levy : ℝ) : EReal) +
    ((∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy : ℝ≥0∞) : EReal)

/-- The cumulant function `κ(q) = Ψ(q) + ∫_{(-∞, 0)} (1 - e^y)^q Λ(dy)`, in `(-∞, ∞]` for
`q ≥ 0`. -/
noncomputable def kappa (q : ℝ) : EReal :=
  c.Psi q + ((∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy : ℝ≥0∞) : EReal)

/-- `κ` as a real function, meaningful where `κ` is finite. -/
noncomputable def kappaReal (q : ℝ) : ℝ := (c.kappa q).toReal

/-- `ω` is a root of `κ`: `ω ≥ 0` and `κ(ω) = 0` (Proposition 2.2 allows any root). -/
def IsRoot (ω : ℝ) : Prop := 0 ≤ ω ∧ c.kappa ω = 0

/-- `ω₊` satisfies `omega+`: `ω₊ > 0`, `κ` is finite in a neighbourhood of `ω₊`, `κ(ω₊) = 0`
and `κ'(ω₊) > 0`. -/
def IsUpperRoot (ω : ℝ) : Prop :=
  0 < ω ∧ (∀ᶠ q in 𝓝 ω, c.kappa q ≠ ⊤) ∧ c.kappa ω = 0 ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivAt c.kappaReal d ω

/-- Cramér's hypothesis `omega-`, with the positivity of the lower root required (as decided for
the formalization; the paper only asks `ω₋ < ω₊`): `0 < ω₋ < ω₊`, `κ(ω₋) = 0`, `κ` is finite on
`[ω₋, ω₊]` and has a finite right derivative at `ω₋`. -/
def IsLowerRoot (ωm ωp : ℝ) : Prop :=
  0 < ωm ∧ ωm < ωp ∧ c.kappa ωm = 0 ∧ (∀ q ∈ Icc ωm ωp, c.kappa q ≠ ⊤) ∧
    ∃ d : ℝ, HasDerivWithinAt c.kappaReal d (Ici ωm) ωm

/-- The standing assumptions of Section 2.1 on the cell process: `Λ` charges `(-∞, 0)` and `κ` has
a root `ω₊` satisfying `omega+` (which forces `Ψ < 0` near `0⁺`). -/
def IsAdmissible (ωp : ℝ) : Prop := c.levy (Iio 0) ≠ 0 ∧ c.IsUpperRoot ωp

end Characteristics

end GrowthFragmentationMartingales
