/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Sections23
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statements of Section 5

Theorem 5.1 (`thm:kappaphi`) and Proposition 5.2 (`prop:hyper`), in the corrected forms of the
provisional decisions P5 and P6 of the plan.

* For each fixed shift `w ≥ 0`, Theorem 5.1 gives three conditions for a locally largest
  representation `Φ(q) = κ_L(w + q)` with `Λ_L` carried by `[-log 2, ∞)`. They are symmetry,
  analytic continuation to `(min(w, 2), ∞)` from the germ `(w, w + r)`, and the inequality
  `15F(4) - 6F(5) - 10F(3) ≥ 0` for the continuation `F`. Here `r` is any positive exponential
  moment of `Λ` (the cut-off convention). These conditions are necessary and sufficient.
  The representation is then unique and assigns **half** the mass of `e^{-wy} Λ(dy)` at
  `-log 2` to equal splits. The last clause tests uniqueness of the shift among those
  satisfying all three conditions.
* Proposition 5.2 assumes `Φ⁺` hypergeometric on its moment domain `(0, γ)`; the identification
  with stable processes conditioned to stay positive (resp. to die continuously at `0`) is stated
  through the `h`-transform of the killed stable process, with the normalization of the stable
  process up to a time constant. The distinguished family `κ_θ` is stated for all
  `1/2 < θ ≤ 3/2`, `θ = 3/2` included.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-! ## Theorem 5.1 -/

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

/-- **Theorem 5.1** (`thm:kappaphi`), corrected (decision P5). Let `Φ = c.Psi` be the Laplace
exponent of a possibly killed Lévy process (cut-off convention) and `r > 0` with
`∫_{y > 1} e^{ry} Λ(dy) < ∞`. For every `w ≥ 0`:
(a) a locally largest representation at `w` exists iff `w` passes the tests;
(b) it is then unique;
(c) its Gaussian coefficient is `s²`, its Lévy measure is `e^{-wy} Λ(dy)` on `(-log 2, ∞)` with half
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

/-! ## Proposition 5.2 -/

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

/-- **Proposition 5.2** (`prop:hyper`), corrected (decision P6). Let `β̂ > 0`, `γ, γ̂ ∈ (0, 1)` and
`c` unkilled with `Φ⁺ = c.Psi` given by `eq:phiplus` on `(0, γ)`. Put `θ = γ + γ̂`, `ρ = γ/θ`.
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

end GrowthFragmentationMartingales
