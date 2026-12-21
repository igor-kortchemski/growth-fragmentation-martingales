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
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Martingales in self-similar growth-fragmentations: cumulant characterization and stable family

Theorem 5.1 (`thm:kappaphi`, which Laplace exponents `Φ` are of the form `κ(w + ·)` for a locally
largest cumulant `κ`) and Proposition 5.2 (`prop:hyper`, the hypergeometric exponents and the
family `κ_θ` related to stable processes) of the paper of J. Bertoin, T. Budd, N. Curien and
I. Kortchemski (Probab. Theory Related Fields 172(3), 663–724, 2018; arXiv:1605.00581), restated
with Mathlib only, with companion statements which show that the drivers, the shifted
characteristics and the stable processes quantified over exist.

Departures from the paper, in the cut-off convention for `Ψ` (`Characteristics`):
* Theorem 5.1 is stated for each fixed shift `w ≥ 0`; the Lévy measure of the representation has
  **half** the mass of `e^{-wy} Λ(dy)` at `-log 2` (the printed `Λ_L` is carried by the open interval
  `(-log 2, ∞)`, so it puts no mass at `-log 2`), and the analytic continuation is only required
  from a positive-width germ `(w, w + r)`, `r` any exponential moment of `Λ`, and is taken analytic
  on `(min(w, 2), ∞)` instead of `[1, ∞)`. The printed "unique quintuple iff unique `w`" is the last clause.
* Proposition 5.2 assumes `Φ⁺` hypergeometric on its moment domain `(0, γ)`; the identification
  with stable processes conditioned to stay positive (resp. to die continuously at `0`) is stated
  through the `h`-transform of the killed stable process, with the normalization of the stable
  process up to a time constant. The family `κ_θ` is stated for all `1/2 < θ ≤ 3/2`.

Each `sorry` stands for a proof to be given in the Solution.
-/

@[expose] public section

set_option autoImplicit false

namespace GrowthFragmentationMartingales

/-! ## Characteristics, `Ψ`, `κ` and their roots -/

section DefsCharacteristics

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

-- Only a spelling: the instance `NormedSpace ℝ ℝ` of the integral in `Psi` found with the
-- Solution's imports, where the imports of this file would find it through inner product spaces.
attribute [local instance high] NormedField.toNormedSpace

/-! Lean names the proof of `Nat.AtLeastTwo` behind a numeral `2, 3, …` as `X._proof_1`. The
theorems below state these proofs under the names that the Solution elaboration assigns, so that
this file and its Solution elaborate every statement identically. They change no statement. -/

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

/-- `κ` as a real function, meaningful where `κ` is finite. -/
noncomputable def kappaReal (q : ℝ) : ℝ := (c.kappa q).toReal

/-- `ω₊` satisfies `omega+`: `ω₊ > 0`, `κ` is finite in a neighbourhood of `ω₊`, `κ(ω₊) = 0`
and `κ'(ω₊) > 0`. -/
def IsUpperRoot (ω : ℝ) : Prop :=
  0 < ω ∧ (∀ᶠ q in 𝓝 ω, c.kappa q ≠ ⊤) ∧ c.kappa ω = 0 ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivAt c.kappaReal d ω

/-- Cramér's hypothesis `omega-`, with the positivity of the lower root required (the paper only
asks `ω₋ < ω₊`): `0 < ω₋ < ω₊`, `κ(ω₋) = 0`, `κ` is finite on `[ω₋, ω₊]` and has a finite right
derivative at `ω₋`. -/
def IsLowerRoot (ωm ωp : ℝ) : Prop :=
  0 < ωm ∧ ωm < ωp ∧ c.kappa ωm = 0 ∧ (∀ q ∈ Icc ωm ωp, c.kappa q ≠ ⊤) ∧
    ∃ d : ℝ, HasDerivWithinAt c.kappaReal d (Ici ωm) ωm

/-- The standing assumptions of Section 2.1 on the cell process: `Λ` charges `(-∞, 0)` and `κ` has
a root `ω₊` satisfying `omega+` (which forces `Ψ < 0` near `0⁺`). -/
def IsAdmissible (ωp : ℝ) : Prop := c.levy (Iio 0) ≠ 0 ∧ c.IsUpperRoot ωp

end Characteristics

end DefsCharacteristics

/-! ## Drivers and cell processes -/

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

/-- The Ulam tree `𝕌`, the word `(u₁, …, uₙ)` stored as `[uₙ, …, u₁]`; `j :: u` is the daughter
`u(j+1)` of `u` in the paper's notation. -/
abbrev Ulam : Type := List ℕ

/-- `(ξ u, ζ u)`, `u ∈ 𝕌`, are independent drivers with characteristics `c`. The cells
`cell α x (ξ ω) (ζ ω)` then have the law `𝒫_x` of the cell system with characteristics
`(c, α)` started from `x`. -/
structure IsCellDriving (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) : Prop where
  isDriver : ∀ u, IsDriver c (fun ω => ξ ω u) (fun ω => ζ ω u) μ
  indep : iIndepFun (fun u ω => (ξ ω u, ζ ω u)) μ

end DefsCellSystem

section DefsShift

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- `c'` has Laplace exponent `q ↦ κ(q + ω)`, the cumulant shifted at `ω` (`Φ⁺` for `ω = ω₊`,
`Φ⁻` for `ω = ω₋`). -/
def Characteristics.IsShiftOf (c' c : Characteristics) (ω : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → c'.Psi q = c.kappa (q + ω)

/-- Cell systems exist: every characteristics `c` has independent drivers indexed by `𝕌`. -/
def ExistsCellDriving : Prop :=
  ∀ c : Characteristics, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ

/-- The shifted characteristics exist (as in Lemma 2.1): if `κ(ω) = 0` for some `ω > 0` and `κ` is
finite on `[ω, ω + r]` for some `r > 0`, there are characteristics `c'` with `Ψ' = κ(ω + ·)`. -/
def ExistsShift : Prop :=
  ∀ (c : Characteristics) (ω : ℝ), 0 < ω → c.kappa ω = 0 →
    (∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc ω (ω + r), c.kappa q ≠ ⊤) →
    ∃ c' : Characteristics, c'.IsShiftOf c ω

end DefsShift

/-! ## The statements -/

section Statements

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal

/-- `Λ_L` (the characteristics `cL`) is a locally largest representation of `Φ = c.Psi` at the
shift `w`: `Λ_L` is carried by `[-log 2, ∞)` and `κ_L(w + q) = Φ(q)` for every `q ≥ 0`. -/
def Characteristics.IsLocallyLargestRep (c : Characteristics) (w : ℝ) (cL : Characteristics) :
    Prop :=
  cL.levy (Iio (-Real.log 2)) = 0 ∧ ∀ q : ℝ, 0 ≤ q → cL.kappa (w + q) = c.Psi q

/-- The measure `e^{-wy} Λ(dy)`. -/
noncomputable def Characteristics.expTiltedLevy (c : Characteristics) (w : ℝ) : Measure ℝ :=
  c.levy.withDensity fun y => ENNReal.ofReal (Real.exp (-w * y))

/-- The symmetry test: `x^{-w} ν(dx)` on `(0, 1)`, with `ν` the image of `Λ` by `exp`, is invariant
under `x ↦ 1 - x`. -/
def Characteristics.SymmetryTest (c : Characteristics) (w : ℝ) : Prop :=
  ((c.expTiltedLevy w).map Real.exp).restrict (Ioo 0 1) =
    (((c.expTiltedLevy w).map Real.exp).restrict (Ioo 0 1)).map (fun x => 1 - x)

/-- The function `f` of `eq:f`, in the cut-off convention:
`f(q) = Φ(q - w) - ∫_{(0,∞)} (e^{qy} - 1 + q (1 - e^y) 1_{y ≤ 1}) e^{-wy} Λ(dy)`. -/
noncomputable def Characteristics.fTest (c : Characteristics) (w q : ℝ) : ℝ :=
  (c.Psi (q - w)).toReal -
    ∫ y in Ioi 0, (Real.exp (q * y) - 1 + q * (if y ≤ 1 then 1 - Real.exp y else 0)) *
      Real.exp (-w * y) ∂c.levy

/-- The analytic test, with germ width `r`: `F` is real-analytic on `(min(w, 2), ∞)` and agrees
with `f` on `(w, w + r)`. -/
def Characteristics.AnalyticTest (c : Characteristics) (w r : ℝ) (F : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ F (Ioi (min w 2)) ∧ ∀ q ∈ Ioo w (w + r), c.fTest w q = F q

/-- All the tests of Theorem 5.1(ii) at the shift `w`, with germ width `r`. -/
def Characteristics.PassesTests (c : Characteristics) (w r : ℝ) : Prop :=
  c.SymmetryTest w ∧ ∃ F : ℝ → ℝ, c.AnalyticTest w r F ∧ 0 ≤ 15 * F 4 - 6 * F 5 - 10 * F 3

/-- **Theorem 5.1** (`thm:kappaphi`), corrected. Let `Φ = c.Psi` be the Laplace exponent of a
possibly killed Lévy process (cut-off convention) and `r > 0` with `∫_{y > 1} e^{ry} Λ(dy) < ∞`.
For every `w ≥ 0`:
(a) a locally largest representation at `w` exists iff `w` passes the tests;
(b) it is then unique;
(c) its Gaussian coefficient is that of `Φ`, its Lévy measure `Λ_L` is carried by `[-log 2, ∞)`, equal to
`e^{-wy} Λ(dy)` on `(-log 2, ∞)` with half
the mass of `e^{-wy} Λ(dy)` at `-log 2`, and its killing rate is `15F(4) - 6F(5) - 10F(3)`.
Finally, (d) a unique pair (representation, shift) exists iff a unique shift passes the tests. -/
def Theorem5_1 : Prop :=
  ∀ (c : Characteristics) (r : ℝ), 0 < r →
    ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ∞ →
    (∀ w : ℝ, 0 ≤ w →
      ((∃ cL, c.IsLocallyLargestRep w cL) ↔ c.PassesTests w r) ∧
      (∀ c₁ c₂, c.IsLocallyLargestRep w c₁ → c.IsLocallyLargestRep w c₂ → c₁ = c₂) ∧
      (∀ cL F, c.IsLocallyLargestRep w cL → c.AnalyticTest w r F →
        cL.sigmaSq = c.sigmaSq ∧
        cL.levy.restrict (Ioi (-Real.log 2)) =
          (c.expTiltedLevy w).restrict (Ioi (-Real.log 2)) ∧
        cL.levy {-Real.log 2} = c.expTiltedLevy w {-Real.log 2} / 2 ∧
        (cL.killing : ℝ) = 15 * F 4 - 6 * F 5 - 10 * F 3)) ∧
    ((∃! p : Characteristics × ℝ, 0 ≤ p.2 ∧ c.IsLocallyLargestRep p.2 p.1) ↔
      ∃! w : ℝ, 0 ≤ w ∧ c.PassesTests w r)

/-- The hypergeometric exponent `eq:phiplus`:
`Φ⁺(z) = - Γ(γ - z)/Γ(-z) · Γ(β̂ + γ̂ + z)/Γ(β̂ + z)`. -/
noncomputable def hyperPhi (βh γ γh z : ℝ) : ℝ :=
  -(Real.Gamma (γ - z) / Real.Gamma (-z)) * (Real.Gamma (βh + γh + z) / Real.Gamma (βh + z))

/-- The cumulant `κ_θ(q) = cos(π(q - θ))/π · Γ(q - θ) Γ(1 + 2θ - q)` on `θ < q < 2θ + 1` (the
printed `cos(π(q-θ))/sin(π(q-2θ)) · Γ(q-θ)/Γ(q-2θ)`, by the reflection formula). -/
noncomputable def kappaTheta (θ q : ℝ) : ℝ :=
  Real.cos (π * (q - θ)) / π * Real.Gamma (q - θ) * Real.Gamma (1 + 2 * θ - q)

/-- `X` is a strictly `θ`-stable Lévy process with positivity parameter `ρ`, normalized up to the
time constant `C > 0`: `E[e^{iλ(X_t - X_s)}] = exp(-(t - s) C |λ|^θ e^{iπθ(1/2 - ρ) sgn λ})`. -/
structure IsStableProcess (θ ρ C : ℝ) {Ω : Type*} [MeasurableSpace Ω] (X : Ω → Path)
    (μ : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurable : ∀ t, Measurable fun ω => X ω t
  cadlag : ∀ ω, IsCadlag (X ω)
  zero : ∀ ω, X ω 0 = 0
  indep : HasIndepIncrements (fun t ω => X ω t) μ
  charFun : ∀ s t : ℝ≥0, s ≤ t → ∀ l : ℝ,
    ∫ ω, Complex.exp (Complex.I * l * (X ω t - X ω s)) ∂μ =
      Complex.exp (-(((t : ℝ) - s) * C * |l| ^ θ : ℝ) *
        Complex.exp (Complex.I * (π * θ * (1 / 2 - ρ) * SignType.sign l)))

/-- The process `Z` (cemetery `0`) has the finite-dimensional laws of the `h`-transform, with
`h(y) = y^e`, of the process `x + X` killed when it leaves `(0, ∞)`: for `s_i ≤ t` and bounded
measurable `g`, `E[g(Z(s_1), …, Z(s_k)); Z(t) > 0] = E[((x + X_t)/x)^e g(x + X(s_i)); x + X > 0 on [0, t]]`. -/
def IsHTransform (e x : ℝ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (X : Ω → Path) (μ : Measure Ω) (Z : Ω' → Path) (ν : Measure Ω') : Prop :=
  ∀ (t : ℝ≥0) (k : ℕ) (s : Fin k → ℝ≥0), (∀ i, s i ≤ t) →
    ∀ g : (Fin k → ℝ) → ℝ, Measurable g → (∃ C, ∀ a, |g a| ≤ C) →
      ∫ w, (open Classical in if 0 < Z w t then g (fun i => Z w (s i)) else 0) ∂ν =
        ∫ ω, (open Classical in if ∀ u ≤ t, 0 < x + X ω u then
          ((x + X ω t) / x) ^ e * g (fun i => x + X ω (s i)) else 0) ∂μ

/-- The self-similar Markov process of index `θ` built by Lamperti's transform from the drivers of
`c` (self-similarity parameter `α = -θ`) is the `h`-transform with `h(y) = y^e` of every strictly
`θ`-stable process with positivity parameter `ρ` and time constant `C`. -/
def Characteristics.IsLampertiStableWith (c : Characteristics) (θ ρ e C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Path), IsStableProcess θ ρ C X μ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ : Ω' → ℝ≥0∞),
      IsDriver c η ζ ν →
      ∀ x : ℝ, 0 < x → IsHTransform e x X μ (fun w => cellProcess (-θ) x (η w) (ζ w)) ν

/-- `IsLampertiStableWith` for some time constant `C > 0`. -/
def Characteristics.IsLampertiStable (c : Characteristics) (θ ρ e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ c.IsLampertiStableWith θ ρ e C

/-- Strictly stable processes exist: for `0 < θ < 2`, `0 < ρ < 1` with `θρ ≤ 1` and `θ(1 - ρ) ≤ 1`
(the admissible positivity parameters) and every time constant `C > 0`. -/
def ExistsStableProcess : Prop :=
  ∀ θ ρ C : ℝ, 0 < θ → θ < 2 → 0 < ρ → ρ < 1 → θ * ρ ≤ 1 → θ * (1 - ρ) ≤ 1 → 0 < C →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Path), IsStableProcess θ ρ C X μ

/-- **Proposition 5.2** (`prop:hyper`), corrected. Let `β̂ > 0`, `γ, γ̂ ∈ (0, 1)` and `c` unkilled
with `Φ⁺ = c.Psi` given by `eq:phiplus` on `(0, γ)`. Put `θ = γ + γ̂`, `ρ = γ/θ`.
(i) Theorem 5.1 applies (some shift has a locally largest representation) iff `β̂ = 1` and
`γ̂ ≤ 1/2`.
(ii) Then the shift is `w = 1 + θ + γ̂`, the killing rate of the representation is
`2 cos(πγ̂) Γ(2θ)/Γ(θ)` (zero iff `θ(1 - ρ) = γ̂ = 1/2`), and when it vanishes the cumulant is `κ_θ`
on `(θ, 2θ + 1)`.
(iii) Then the Lamperti process of `Φ⁺` (index `θ`) is the `θ`-stable process with positivity
parameter `ρ` conditioned to stay positive (`h(y) = y^{θ(1 - ρ)}`).
(iv) The distinguished family: for every `1/2 < θ ≤ 3/2` there is an unkilled locally largest
`κ = κ_θ` on `(θ, 2θ + 1)`, with Cramér roots `ω₋ = θ + 1/2 < ω₊ = θ + 3/2`, whose spine exponents
`Φ^± = κ(ω_± + ·)` are the Lamperti exponents of the `θ`-stable process with `θ(1 - ρ) = 1/2`
conditioned to stay positive (`h(y) = y^{1/2}`), resp. to die continuously at `0`
(`h(y) = y^{-1/2}`), for one and the same stable process. -/
def Proposition5_2 : Prop :=
  (∀ (βh γ γh : ℝ), 0 < βh → γ ∈ Ioo (0 : ℝ) 1 → γh ∈ Ioo (0 : ℝ) 1 →
    ∀ c : Characteristics, c.killing = 0 →
      (∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi βh γ γh q : EReal)) →
      ((∃ w cL, 0 ≤ w ∧ c.IsLocallyLargestRep w cL) ↔ βh = 1 ∧ γh ≤ 1 / 2) ∧
      (βh = 1 → γh ≤ 1 / 2 →
        (∀ w cL, 0 ≤ w → c.IsLocallyLargestRep w cL →
          w = 1 + (γ + γh) + γh ∧
          (cL.killing : ℝ) = 2 * Real.cos (π * γh) * Real.Gamma (2 * (γ + γh)) /
            Real.Gamma (γ + γh) ∧
          (cL.killing = 0 ↔ γh = 1 / 2) ∧
          (cL.killing = 0 → ∀ q ∈ Ioo (γ + γh) (2 * (γ + γh) + 1),
            cL.kappa q = (kappaTheta (γ + γh) q : EReal))) ∧
        c.IsLampertiStable (γ + γh) (γ / (γ + γh)) γh)) ∧
  ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∃ cL : Characteristics,
    cL.killing = 0 ∧ cL.levy (Iio (-Real.log 2)) = 0 ∧
    (∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)) ∧
    cL.IsAdmissible (θ + 3 / 2) ∧ cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) ∧
    ∀ cp cm : Characteristics, cp.IsShiftOf cL (θ + 3 / 2) → cm.IsShiftOf cL (θ + 1 / 2) →
      ∃ C : ℝ, 0 < C ∧ cp.IsLampertiStableWith θ (1 - 1 / (2 * θ)) (1 / 2) C ∧
        cm.IsLampertiStableWith θ (1 - 1 / (2 * θ)) (-1 / 2) C

end Statements

/-! ## The compared theorems -/

/-- Companion statement: cell systems, hence drivers, exist for every characteristics. -/
theorem existsCellDriving : ExistsCellDriving := by
  sorry

/-- Companion statement: the shifted characteristics exist. -/
theorem existsShift : ExistsShift := by
  sorry

/-- Companion statement: strictly stable processes exist. -/
theorem existsStableProcess : ExistsStableProcess := by
  sorry

/-- **Theorem 5.1** (`thm:kappaphi`): the locally largest representations of a Laplace exponent. -/
theorem theorem5_1 : Theorem5_1 := by
  sorry

/-- **Proposition 5.2** (`prop:hyper`): hypergeometric exponents and the family `κ_θ`. -/
theorem proposition5_2 : Proposition5_2 := by
  sorry

end GrowthFragmentationMartingales
