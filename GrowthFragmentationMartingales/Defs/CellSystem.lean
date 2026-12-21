/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Characteristics
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Data.Set.Card

/-!
# Self-similar cell processes and cell systems

Sections 2.1 and 2.2 of the paper.

* A **driver** with characteristics `c` is a pair `(ξ, ζ)`: a càdlàg real Lévy process `ξ` with
  Laplace exponent `Ψ + k`, and an independent exponential time `ζ` of rate `k` (`ζ = ∞` if
  `k = 0`). The process killed at `ζ` has Laplace exponent `Ψ` (`EqLap`).
* The **cell process** started from `x > 0` with index `α` is the Lamperti transform
  `X(t) = x exp ξ(τ(t x^α))`, `τ` the inverse of `r ↦ ∫_0^{r ∧ ζ} e^{-α ξ(s)} ds`, defined for
  `t < x^{-α} ∫_0^ζ e^{-α ξ(s)} ds`. After its lifetime the cell is at the cemetery `∂`, encoded
  by the value `0`. Sizes of living cells are positive.
* The **negative jumps** of a cell are its jumps `X(s) - X(s-) < 0` at times `s` where it is still
  alive (`X(s) > 0`): a killing is not a birth. They are ranked by decreasing size and, for equal
  sizes, by decreasing time, as in the paper.
* A **cell system** is driven by independent drivers indexed by the Ulam tree. The daughter `j :: u`
  starts at the time of the negative jump of rank `j` of `u` (`j = 0, 1, …`; the paper starts at
  `1`), with size the size of that jump, and is at `∂` at all ages if there is no such jump.

The Ulam tree is `List ℕ`, with the word `(u₁, …, uₙ)` stored as `[uₙ, …, u₁]`, as in the
formalization of arXiv:1507.02265.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- A path: a real function of time `t ≥ 0`. -/
abbrev Path : Type := ℝ≥0 → ℝ

/-! ## Drivers -/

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

/-- The process `ξ` is lattice: there is `h > 0` with `ξ(t) ∈ h ℤ` for all `t`, almost surely. A
cell process is geometric if and only if its driver is lattice. -/
def IsLatticeProcess {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Path) (μ : Measure Ω) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ᵐ ω ∂μ, ∀ t, ∃ n : ℤ, ξ ω t = n * h

/-! ## Lamperti transform with killing -/

/-- `∫_0^{r ∧ ζ} e^{-α y(s)} ds`. -/
noncomputable def lampertiClock (α : ℝ) (y : Path) (ζ : ℝ≥0∞) (r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (r : ℝ), (Ioi 0 ∩ {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}).indicator
    (fun s => ENNReal.ofReal (Real.exp (-α * y s.toNNReal))) s

/-- `∫_0^ζ e^{-α y(s)} ds`. -/
noncomputable def lampertiTotal (α : ℝ) (y : Path) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}.indicator
    (fun s => ENNReal.ofReal (Real.exp (-α * y s.toNNReal))) s

/-- The cell process of index `α` started from `x`, driven by `(y, ζ)`:
`x exp y(τ(t x^α))` for `t x^α < ∫_0^ζ e^{-α y(s)} ds`, with
`τ(s) = inf {r ≥ 0 : ∫_0^{r ∧ ζ} e^{-α y} > s}`, and `0` (the cemetery) afterwards. It is `0` at all
times if `x ≤ 0`. -/
noncomputable def cellProcess (α : ℝ) (x : ℝ) (y : Path) (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  open Classical in
  if 0 < x ∧ ENNReal.ofReal (t * x ^ α) < lampertiTotal α y ζ then
    x * Real.exp (y (sInf {r | ENNReal.ofReal (t * x ^ α) < lampertiClock α y ζ r}))
  else 0

/-- The lifetime `x^{-α} ∫_0^ζ e^{-α y(s)} ds` of the cell process started from `x > 0`. -/
noncomputable def cellLifetime (α : ℝ) (x : ℝ) (y : Path) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (x ^ (-α)) * lampertiTotal α y ζ

/-! ## Negative jumps -/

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

/-! ## Cell systems -/

/-- The Ulam tree; `j :: u` is the daughter `u(j+1)` of `u` in the paper's notation. -/
abbrev Ulam : Type := List ℕ

/-- The cell `𝒳_u` as a function of its age, in the cell system of index `α` started from `x`
and driven by the drivers `(y u, ζ u)`, `u ∈ 𝕌`. -/
noncomputable def cell (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : Ulam → Path
  | [] => cellProcess α x (y []) (ζ [])
  | j :: u => cellProcess α (negJumpSize (cell α x y ζ u) j) (y (j :: u)) (ζ (j :: u))

/-- The birth time `b_u`: `b_∅ = 0` and `b_{u(j+1)} = b_u + β_{j+1}(𝒳_u)`; `∞` if the daughter
does not exist. -/
noncomputable def birthTime (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : Ulam → ℝ≥0∞
  | [] => 0
  | j :: u => birthTime α x y ζ u + negJumpTime (cell α x y ζ u) j

/-- The size `𝒳_u(t - b_u)` of the cell `u` at time `t` (`0` before its birth or after its
death). -/
noncomputable def cellAt (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam) (t : ℝ≥0) :
    ℝ :=
  open Classical in
  if birthTime α x y ζ u ≤ t then cell α x y ζ u (t - (birthTime α x y ζ u).toNNReal) else 0

/-- `(ξ u, ζ u)`, `u ∈ 𝕌`, are independent drivers with characteristics `c`. The cells
`cell α x (ξ ω) (ζ ω)` then have the law `𝒫_x` of the cell system with characteristics
`(c, α)` started from `x`. -/
structure IsCellDriving (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) : Prop where
  isDriver : ∀ u, IsDriver c (fun ω => ξ ω u) (fun ω => ζ ω u) μ
  indep : iIndepFun (fun u ω => (ξ ω u, ζ ω u)) μ

/-! ## Generations, the genealogical sums and filtrations -/

/-- `∑_{|u| = n} 𝒳_u(0)^q`, in `[0, ∞]`; cells at `∂` do not count. -/
noncomputable def genSum (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n},
    (if 0 < cell α x y ζ u 0 then ENNReal.ofReal (cell α x y ζ u 0 ^ q) else 0)

/-- The genealogical martingale `𝓜(n) = ∑_{|u| = n+1} 𝒳_u(0)^ω`, for a root `ω` of `κ`
(`𝓜⁺` for `ω = ω₊`, `𝓜⁻` for `ω = ω₋`). -/
noncomputable def genMartingale (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (ω : ℝ) (n : ℕ) :
    ℝ≥0∞ :=
  genSum α x y ζ ω (n + 1)

/-- `𝒢_n = σ(𝒳_u : |u| ≤ n)`, the sigma-field generated by the cells of generation at most `n`,
in the cell system driven by `(ξ, ζ)`. -/
@[instance_reducible]
noncomputable def genFiltration {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (u : Ulam) (_ : u.length ≤ n), ⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun ω => cell α x (ξ ω) (ζ ω) u t) inferInstance

end GrowthFragmentationMartingales
