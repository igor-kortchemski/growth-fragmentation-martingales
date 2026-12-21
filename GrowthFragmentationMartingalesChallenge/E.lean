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
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Martingales in self-similar growth-fragmentations: the law of the intrinsic area

Corollary 6.7 (`cor:area`) of the paper of J. Bertoin, T. Budd, N. Curien and I. Kortchemski
(Probab. Theory Related Fields 172(3), 663–724, 2018; arXiv:1605.00581), restated with Mathlib
only: for `1/2 < θ ≤ 3/2`, the terminal value `𝓜⁻(∞)` of the genealogical martingale at
`ω₋ = θ + 1/2` of a growth-fragmentation with cumulant `κ_θ`, started from `1`, has the law of a
positive `1/(θ + 1/2)`-stable variable biased by `x ↦ 1/x`. Companion statements show that the
hypotheses can be met: cell systems, characteristics with cumulant `κ_θ` and the positive stable
laws exist.

The statement covers every characteristics whose cumulant is `κ_θ` on `(θ, 2θ + 1)` and every
self-similarity index `α`, in the cut-off convention for `Ψ` (`Characteristics`). The equality in law
is written in `[0, ∞]`, so it includes `𝓜⁻(∞) < ∞` almost surely.

Each `sorry` stands for a proof to be given in the Solution.
-/

@[expose] public section

set_option autoImplicit false

namespace GrowthFragmentationMartingales

/-! Lean names the proof of `Nat.AtLeastTwo` behind a numeral `2, 3, …` as `X._proof_1`. The
theorems below state these proofs under the names that the Solution elaboration assigns, so that
this file and its Solution elaborate every statement identically. They change no statement. -/

/-! ## Characteristics, `Ψ` and `κ` -/

section DefsCharacteristics

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

-- Only a spelling: the instance `NormedSpace ℝ ℝ` of the integral in `Psi` found with the
-- Solution's imports, where the imports of this file would find it through inner product spaces.
attribute [local instance high] NormedField.toNormedSpace

set_option linter.auxLemma false in
/-- The proof of `Nat.AtLeastTwo 2` behind the numeral `2` in `Psi`. -/
theorem Characteristics.Psi._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

set_option linter.auxLemma false in
attribute [local instance high] Characteristics.Psi._proof_1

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
for `q ≥ 0` (the cut-off convention: the integral over `y > 1` is taken in `[0, ∞]`). -/
noncomputable def Psi (q : ℝ) : EReal :=
  ((-(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      ∫ y in Iic 1, (Real.exp (q * y) - 1 + q * (1 - Real.exp y)) ∂c.levy : ℝ) : EReal) +
    ((∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy : ℝ≥0∞) : EReal)

/-- The cumulant function `κ(q) = Ψ(q) + ∫_{(-∞, 0)} (1 - e^y)^q Λ(dy)`, in `(-∞, ∞]` for
`q ≥ 0`. -/
noncomputable def kappa (q : ℝ) : EReal :=
  c.Psi q + ((∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy : ℝ≥0∞) : EReal)

end Characteristics

end DefsCharacteristics

/-! ## Cell processes and cell systems -/

section DefsCellSystem

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- A path: a real function of time `t ≥ 0`. -/
abbrev Path : Type := ℝ≥0 → ℝ

/-- `(ξ, ζ)` is a driver with characteristics `c` under `μ`: `ξ` is a càdlàg Lévy process started
from `0` with `E[e^{q (ξ(t) - ξ(s))}] = e^{(t - s)(Ψ(q) + k)}` for `s ≤ t` and every `q ≥ 0` with
`Ψ(q) < ∞` (these identities determine the law of `ξ`), and `ζ` is independent of `ξ`, with
`P(ζ > t) = e^{-k t}`. -/
structure IsDriver (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Path)
    (ζ : Ω → ℝ≥0∞) (μ : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurable : ∀ t, Measurable fun ω => ξ ω t
  measurable_lifetime : Measurable ζ
  cadlag : ∀ ω, IsCadlag (ξ ω)
  zero : ∀ ω, ξ ω 0 = 0
  indep : HasIndepIncrements (fun t ω => ξ ω t) μ
  laplace : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q → c.Psi q ≠ ⊤ →
    mgf (fun ω => ξ ω t - ξ ω s) μ q = Real.exp (((t : ℝ) - s) * ((c.Psi q).toReal + c.killing))
  indepFun_lifetime : IndepFun ζ ξ μ
  lifetime_gt : ∀ t : ℝ≥0, μ {ω | (t : ℝ≥0∞) < ζ ω} = ENNReal.ofReal (Real.exp (-(c.killing * t)))

/-- `∫_0^{r ∧ ζ} e^{-α y(s)} ds`. -/
noncomputable def lampertiClock (α : ℝ) (y : Path) (ζ : ℝ≥0∞) (r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (r : ℝ), (Ioi 0 ∩ {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}).indicator
    (fun s => ENNReal.ofReal (Real.exp (-α * y s.toNNReal))) s

/-- `∫_0^ζ e^{-α y(s)} ds`. -/
noncomputable def lampertiTotal (α : ℝ) (y : Path) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}.indicator
    (fun s => ENNReal.ofReal (Real.exp (-α * y s.toNNReal))) s

/-- The cell process of index `α` started from `x`, driven by `(y, ζ)` (Lamperti's transform):
`x exp y(τ(t x^α))` for `t x^α < ∫_0^ζ e^{-α y(s)} ds`, with
`τ(s) = inf {r ≥ 0 : ∫_0^{r ∧ ζ} e^{-α y} > s}`, and `0` (the cemetery) afterwards. It is `0` at all
times if `x ≤ 0`. -/
noncomputable def cellProcess (α : ℝ) (x : ℝ) (y : Path) (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  open Classical in
  if 0 < x ∧ ENNReal.ofReal (t * x ^ α) < lampertiTotal α y ζ then
    x * Real.exp (y (sInf {r | ENNReal.ofReal (t * x ^ α) < lampertiClock α y ζ r}))
  else 0

/-- `|Δ₋ f(s)|`: the size `f(s-) - f(s)` of a negative jump of `f` at `s` at which `f` is still
alive (`f(s) > 0`), and `0` otherwise. A jump to the cemetery `0` is not counted. -/
noncomputable def negJump (f : Path) (s : ℝ≥0) : ℝ :=
  open Classical in
  if 0 < f s ∧ f s < Function.leftLim f s then Function.leftLim f s - f s else 0

/-- `t` is the time of the negative jump of rank `j = 0, 1, 2, …` of `f`: negative jumps are
ranked by decreasing size and, for equal sizes, by decreasing time, and exactly `j` of them come
before it. -/
def IsRankedNegJump (f : Path) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < negJump f t ∧
    {s | negJump f t < negJump f s ∨ (negJump f s = negJump f t ∧ t < s)}.encard = j

/-- The time `β_{j+1}` of the negative jump of rank `j` of `f`; `∞` if there is none. -/
noncomputable def negJumpTime (f : Path) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsRankedNegJump f j t), (t : ℝ≥0∞)

/-- The size `x_{j+1}` of the negative jump of rank `j` of `f`; `0` (standing for `∂`) if there
is none. -/
noncomputable def negJumpSize (f : Path) (j : ℕ) : ℝ :=
  open Classical in
  if ∃ t, IsRankedNegJump f j t then negJump f (negJumpTime f j).toNNReal else 0

/-- The Ulam tree `𝕌`, the word `(u₁, …, uₙ)` stored as `[uₙ, …, u₁]`; `j :: u` is the daughter
`u(j+1)` of `u` in the paper's notation. -/
abbrev Ulam : Type := List ℕ

/-- The cell `𝒳_u` as a function of its age, in the cell system of index `α` started from `x`
and driven by the drivers `(y u, ζ u)`, `u ∈ 𝕌`: the daughter `j :: u` starts with the size of the
negative jump of rank `j` of `u`, and is at `0` at all ages if there is no such jump. -/
noncomputable def cell (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : Ulam → Path
  | [] => cellProcess α x (y []) (ζ [])
  | j :: u => cellProcess α (negJumpSize (cell α x y ζ u) j) (y (j :: u)) (ζ (j :: u))

/-- `(ξ u, ζ u)`, `u ∈ 𝕌`, are independent drivers with characteristics `c`. The cells
`cell α x (ξ ω) (ζ ω)` then have the law `𝒫_x` of the cell system with characteristics
`(c, α)` started from `x`. -/
structure IsCellDriving (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) : Prop where
  isDriver : ∀ u, IsDriver c (fun ω => ξ ω u) (fun ω => ζ ω u) μ
  indep : iIndepFun (fun u ω => (ξ ω u, ζ ω u)) μ

/-- `∑_{|u| = n} 𝒳_u(0)^q`, in `[0, ∞]`; cells at `∂` do not count. -/
noncomputable def genSum (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n},
    (if 0 < cell α x y ζ u 0 then ENNReal.ofReal (cell α x y ζ u 0 ^ q) else 0)

/-- The genealogical martingale `𝓜(n) = ∑_{|u| = n+1} 𝒳_u(0)^ω`, for a root `ω` of `κ`
(`𝓜⁺` for `ω = ω₊`, `𝓜⁻` for `ω = ω₋`). -/
noncomputable def genMartingale (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (ω : ℝ) (n : ℕ) :
    ℝ≥0∞ :=
  genSum α x y ζ ω (n + 1)

end DefsCellSystem

section DefsPopulation

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

variable (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)

/-- The terminal value `𝓜(∞) = lim 𝓜(n)` of a genealogical martingale, defined as a `liminf`
(the limit exists almost surely for the martingales of the paper). -/
noncomputable def genLimit (ω : ℝ) : ℝ≥0∞ :=
  liminf (fun n => genMartingale α x y ζ ω n) atTop

end DefsPopulation

section DefsExistence

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- Cell systems exist: every characteristics `c` has independent drivers indexed by `𝕌`. -/
def ExistsCellDriving : Prop :=
  ∀ c : Characteristics, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ

end DefsExistence

/-! ## The cumulant `κ_θ` -/

section DefsKappaTheta

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal

set_option linter.auxLemma false in
/-- The proof of `Nat.AtLeastTwo 2` behind the numeral `2`, under the name of the Solution. -/
theorem Characteristics.IsLocallyLargestRep._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

set_option linter.auxLemma false in
attribute [local instance high] Characteristics.IsLocallyLargestRep._proof_1

/-- The cumulant `κ_θ(q) = cos(π(q - θ))/π · Γ(q - θ) Γ(1 + 2θ - q)` on `θ < q < 2θ + 1` (the
printed `cos(π(q-θ))/sin(π(q-2θ)) · Γ(q-θ)/Γ(q-2θ)`, by the reflection formula). -/
noncomputable def kappaTheta (θ q : ℝ) : ℝ :=
  Real.cos (π * (q - θ)) / π * Real.Gamma (q - θ) * Real.Gamma (1 + 2 * θ - q)

end DefsKappaTheta

/-! ## The statement -/

section Statements

open MeasureTheory ProbabilityTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal

set_option linter.auxLemma false in
/-- The proof of `Nat.AtLeastTwo 2` behind the numeral `2`, under the name of the Solution. -/
theorem IsKappaThetaCell._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

set_option linter.auxLemma false in
/-- The proof of `Nat.AtLeastTwo 3` behind the numeral `3`, under the name of the Solution. -/
theorem c0Const._proof_1 : Nat.AtLeastTwo (2 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 2 (@Nat.instNeZeroSucc 1)

set_option linter.auxLemma false in
attribute [local instance high] IsKappaThetaCell._proof_1 c0Const._proof_1

/-- `cL` is the characteristics of the Eve cell of the growth-fragmentation with cumulant `κ_θ`, in
locally largest form: unkilled, with Lévy measure carried by `[-log 2, ∞)`, and `κ = κ_θ` on
`(θ, 2θ + 1)`. -/
def IsKappaThetaCell (θ : ℝ) (cL : Characteristics) : Prop :=
  cL.killing = 0 ∧ cL.levy (Iio (-Real.log 2)) = 0 ∧
    ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)

/-- `ρ` is the law of the positive `β`-stable variable `𝔖_•(β)`:
`E[e^{-s 𝔖_•(β)}] = exp(-(Γ(1 + 1/β) s)^β)` for `s ≥ 0`. -/
def IsPositiveStable (β : ℝ) (ρ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ (Iic 0) = 0 ∧
    ∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-(s * x)) ∂ρ = Real.exp (-((Real.Gamma (1 + 1 / β) * s) ^ β))

/-- The positive `β`-stable law with Laplace transform `exp(-(Γ(1 + 1/β) s)^β)` exists, `0 < β < 1`. -/
def ExistsPositiveStable : Prop := ∀ β ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure ℝ, IsPositiveStable β ρ

/-- The characteristics of the growth-fragmentation with cumulant `κ_θ`, in locally largest form,
exist for every `1/2 < θ ≤ 3/2` (a consequence of Proposition 5.2(iv)). -/
def ExistsKappaThetaCell : Prop :=
  ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∃ cL : Characteristics, IsKappaThetaCell θ cL

/-- **Corollary 6.7** (`cor:area`). Fix `θ ∈ (1/2, 3/2]`. The intrinsic area `𝓜⁻_θ(∞)` of a
growth-fragmentation with cumulant function `κ_θ`, started from `1`, has the law of
`𝔖(1/(θ + 1/2))`, the variable `𝔖_•(1/(θ + 1/2))` biased by `x ↦ 1/x`: for every measurable
`g : [0, ∞] → [0, ∞]`, `E[g(𝓜⁻(∞))] = E[g(𝔖_•) / 𝔖_•]`.

The statement covers every characteristics whose cumulant is `κ_θ` on `(θ, 2θ + 1)` (as printed:
the law of the growth-fragmentation only depends on its cumulant and on `α`) and every
self-similarity index `α`; the intrinsic area is the terminal value `𝓜⁻(∞)` of the genealogical
martingale at `ω₋ = θ + 1/2`. The equality in law is written in `[0, ∞]`, so it includes
`𝓜⁻(∞) < ∞` almost surely. -/
def Corollary6_7 : Prop :=
  ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∀ cL : Characteristics,
    (∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)) →
  ∀ (α : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving cL ξ ζ μ →
  ∀ ρ : Measure ℝ, IsPositiveStable (1 / (θ + 1 / 2)) ρ →
  ∀ g : ℝ≥0∞ → ℝ≥0∞, Measurable g →
    ∫⁻ w, g (genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)) ∂μ =
      ∫⁻ x, g (ENNReal.ofReal x) * ENNReal.ofReal (1 / x) ∂ρ

end Statements

/-! ## The compared theorems -/

/-- Companion statement: cell systems exist. -/
theorem existsCellDriving : ExistsCellDriving := by
  sorry

/-- Companion statement: the positive stable laws exist. -/
theorem existsPositiveStable : ExistsPositiveStable := by
  sorry

/-- Companion statement: characteristics with cumulant `κ_θ` exist. -/
theorem existsKappaThetaCell : ExistsKappaThetaCell := by
  sorry

/-- **Corollary 6.7** (`cor:area`): the law of the intrinsic area. -/
theorem corollary6_7 : Corollary6_7 := by
  sorry

end GrowthFragmentationMartingales
