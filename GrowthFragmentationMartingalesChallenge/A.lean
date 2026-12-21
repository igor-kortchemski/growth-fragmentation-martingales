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

/-!
# Martingales in self-similar growth-fragmentations: intrinsic martingales and many-to-one

Theorem 3.3 (`T1`, the many-to-one formula), Corollary 3.5 (`C3`, the martingales `M⁺` and `M⁻`) and
Theorem 3.7 (`T3`, the intrinsic area and the terminal value of `M⁻`) of the paper of J. Bertoin,
T. Budd, N. Curien and I. Kortchemski (Probab. Theory Related Fields 172(3), 663–724, 2018;
arXiv:1605.00581), restated with Mathlib only, with three companion statements which show that the
hypotheses can be met: cell systems, the shifted characteristics and the intrinsic area measure
exist.

Each statement quantifies over every probability space carrying the random objects, whose laws are
fixed by `IsDriver` and `IsCellDriving`. Departures from the paper: the cut-off convention for `Ψ`
(`Characteristics`), `ω₋ > 0` in Cramér's hypothesis (`IsLowerRoot`), and non-lattice spines in the
asymptotics of Corollary 3.5(ii) (with constants independent of `x`).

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

/-- The process `ξ` is lattice: there is `h > 0` with `ξ(t) ∈ h ℤ` for all `t`, almost surely. A
cell process is geometric if and only if its driver is lattice. -/
def IsLatticeProcess {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Path) (μ : Measure Ω) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ᵐ ω ∂μ, ∀ t, ∃ n : ℤ, ξ ω t = n * h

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

/-! ## The growth-fragmentation, its filtrations, and the intrinsic area measure -/

section DefsPopulation

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

variable (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)

/-- The enriched population `X̄(t) = ∑_{u alive at t} δ_{(𝒳_u(t - b_u), |u|)}`. -/
noncomputable def enrichedPop (t : ℝ≥0) : Measure (ℝ × ℕ) :=
  Measure.sum fun u : Ulam =>
    open Classical in
    if 0 < cellAt α x y ζ u t then Measure.dirac (cellAt α x y ζ u t, u.length) else 0

/-- The population `X(t) = ∑_{u alive at t} δ_{𝒳_u(t - b_u)}` (the growth-fragmentation). -/
noncomputable def pop (t : ℝ≥0) : Measure ℝ := (enrichedPop α x y ζ t).map Prod.fst

/-- `F_q(X(t)) = ∑_{u alive at t} 𝒳_u(t - b_u)^q`, in `[0, ∞]`. -/
noncomputable def popSum (q : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' u : Ulam,
    open Classical in
    if 0 < cellAt α x y ζ u t then ENNReal.ofReal (cellAt α x y ζ u t ^ q) else 0

/-- `ℱ̄_t = σ(X̄(s) : s ≤ t)` for the cell system driven by `(ξ, ζ)` (the space of measures carries
its Giry sigma-field, generated by the evaluations `m ↦ m(B)`). -/
@[instance_reducible]
noncomputable def enrichedFiltration {Ω : Type*} (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω => enrichedPop α x (ξ ω) (ζ ω) s) inferInstance

/-- `ℱ_t = σ(X(s) : s ≤ t)`. -/
@[instance_reducible]
noncomputable def popFiltration {Ω : Type*} (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω => pop α x (ξ ω) (ζ ω) s) inferInstance

/-- The terminal value `𝓜(∞) = lim 𝓜(n)` of a genealogical martingale, defined as a `liminf`
(the limit exists almost surely for the martingales of the paper). -/
noncomputable def genLimit (ω : ℝ) : ℝ≥0∞ :=
  liminf (fun n => genMartingale α x y ζ ω n) atTop

/-- The ancestor `ℓ(n)` at generation `n` of the leaf `ℓ : ℕ → ℕ` of `∂𝕌` (the word
`ℓ 0, …, ℓ (n-1)`, stored reversed). -/
def leafAncestor (ℓ : ℕ → ℕ) (n : ℕ) : Ulam := (List.ofFn fun i : Fin n => ℓ i).reverse

/-- `b_ℓ = lim ↑ b_{ℓ(n)}`. -/
noncomputable def leafBirthTime (ℓ : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ n, birthTime α x y ζ (leafAncestor ℓ n)

/-- `v(i) = u` for `i = |u|`: `u` is an ancestor of `v` (`u` itself included). -/
def IsAncestor (u v : Ulam) : Prop := u <:+ v

/-- `𝒜` is the intrinsic area measure of the cell system for the exponent `ω₋`: for every
`u ∈ 𝕌`, `𝒜(B(u)) = lim_n ∑_{|v| = n, v(|u|) = u} 𝒳_v(0)^{ω₋}`, with `B(u)` the leaves that
descend from `u`. -/
def IsAreaMeasure (ωm : ℝ) (A : Measure (ℕ → ℕ)) : Prop :=
  ∀ u : Ulam, Tendsto
    (fun n => ∑' v : {v : Ulam // v.length = n ∧ IsAncestor u v},
      (open Classical in
        if 0 < cell α x y ζ v 0 then ENNReal.ofReal (cell α x y ζ v 0 ^ ωm) else 0))
    atTop (𝓝 (A {ℓ | leafAncestor ℓ u.length = u}))

end DefsPopulation

/-! ## The statements -/

section Statements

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

/-- Under Cramér's hypothesis, the intrinsic area measure exists. -/
def ExistsAreaMeasure : Prop :=
  ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      ∃ A : Ω → Measure (ℕ → ℕ), Measurable A ∧ ∀ᵐ ω ∂μ, IsAreaMeasure α x (ξ ω) (ζ ω) ωm (A ω)

/-- **Theorem 3.3** (`T1`), the many-to-one formula. For `x > 0` and `t ≥ 0`,
`μ_t^x(dy) = (x/y)^{ω₊} P⁺_x(Y⁺(t) ∈ dy)` on `(0, ∞)`, where `μ_t^x` is the intensity of `X(t)`
under `𝒫_x` and `Y⁺` is the cell process with characteristics `(Φ⁺, α)`: for every measurable
`f ≥ 0`, `E_x[∑_i f(X_i(t))] = E⁺_x[(x / Y⁺(t))^{ω₊} f(Y⁺(t)); Y⁺(t) alive]`. -/
def Theorem3_3 : Prop :=
  ∀ (c c' : Characteristics) (ωp α x : ℝ), c.IsAdmissible ωp → c'.IsShiftOf c ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
      IsDriver c' η ζ' ν →
    ∀ (t : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ ω, ∑' u : Ulam,
          (open Classical in
            if 0 < cellAt α x (ξ ω) (ζ ω) u t then f (cellAt α x (ξ ω) (ζ ω) u t) else 0) ∂μ =
        ∫⁻ ω', (open Classical in
            if 0 < cellProcess α x (η ω') (ζ' ω') t then
              ENNReal.ofReal ((x / cellProcess α x (η ω') (ζ' ω') t) ^ ωp) *
                f (cellProcess α x (η ω') (ζ' ω') t)
            else 0) ∂ν

/-- **Corollary 3.5** (`C3`), with `M^±(t) = ∑_i X_i(t)^{ω±}` and the natural filtration
`(ℱ_t)` of `X`. (i) For `α ≤ 0`, `M⁺` is a martingale; for `α > 0`, `M⁺` is a supermartingale
and `E_x[M⁺(t)] → 0`. (ii) Under Cramér's hypothesis: for `α ≥ 0`, `M⁻` is a martingale; for
`α < 0`, `M⁻` is a supermartingale and, if `η⁻` is not lattice,
`E_x[M⁻(t)] ∼ C x^{ω₊} t^{(ω₊ - ω₋)/α}` for some `C > 0`; for `α > 0`, if `η⁺` is not lattice,
`E_x[M⁺(t)] ∼ C' x^{ω₋} t^{-(ω₊ - ω₋)/α}` for some `C' > 0`; the constants do not depend on `x`.
Here `η^±` is the Lévy process with Laplace exponent `Φ^±(q) = κ(q + ω±)` (the non-lattice
conditions are added to the printed statement). -/
def Corollary3_5 : Prop :=
  (∀ (c : Characteristics) (ωp α x : ℝ), c.IsAdmissible ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      let M : ℝ → ℝ≥0 → Ω → ℝ := fun ω t w => (popSum α x (ξ w) (ζ w) ω t).toReal
      let F : ℝ≥0 → MeasurableSpace Ω := popFiltration α x ξ ζ
      ((α ≤ 0 → ∀ s t : ℝ≥0, s ≤ t → Integrable (M ωp t) μ ∧ μ[M ωp t | F s] =ᵐ[μ] M ωp s) ∧
        (0 < α → (∀ s t : ℝ≥0, s ≤ t → Integrable (M ωp t) μ ∧ μ[M ωp t | F s] ≤ᵐ[μ] M ωp s) ∧
          Tendsto (fun t : ℝ≥0 => ∫ w, M ωp t w ∂μ) atTop (𝓝 0))) ∧
      ∀ ωm : ℝ, c.IsLowerRoot ωm ωp →
        (0 ≤ α → ∀ s t : ℝ≥0, s ≤ t → Integrable (M ωm t) μ ∧ μ[M ωm t | F s] =ᵐ[μ] M ωm s) ∧
        (α < 0 → ∀ s t : ℝ≥0, s ≤ t → Integrable (M ωm t) μ ∧ μ[M ωm t | F s] ≤ᵐ[μ] M ωm s)) ∧
  ∀ (c : Characteristics) (ωp ωm α : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp →
    let NonLattice : ℝ → Prop := fun ω => ∀ c' : Characteristics, c'.IsShiftOf c ω →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
        IsDriver c' η ζ' ν → ¬ IsLatticeProcess η ν
    (α < 0 → NonLattice ωm → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
        (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ → Tendsto
        (fun t : ℝ≥0 => (∫ w, (popSum α x (ξ w) (ζ w) ωm t).toReal ∂μ) /
          (x ^ ωp * (t : ℝ) ^ ((ωp - ωm) / α))) atTop (𝓝 C)) ∧
    (0 < α → NonLattice ωp → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
        (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ → Tendsto
        (fun t : ℝ≥0 => (∫ w, (popSum α x (ξ w) (ζ w) ωp t).toReal ∂μ) /
          (x ^ ωm * (t : ℝ) ^ (-(ωp - ωm) / α))) atTop (𝓝 C))

/-- **Theorem 3.7** (`T3`), under Cramér's hypothesis, with `𝒜` the intrinsic area measure.
(i) For every `t ≥ 0`, `𝓔_x[𝓜⁻(∞) | ℱ̄_t] = 𝒜({ℓ : b_ℓ ≤ t}) + M⁻(t)`. (ii) If `α ≥ 0`, then
`𝒜({ℓ : b_ℓ < ∞}) = 0` almost surely, `M⁻` is bounded in `L^p` for every `0 < p < ω₊/ω₋`, and
`M⁻(∞) = 𝓜⁻(∞)` almost surely. -/
def Theorem3_7 : Prop :=
  ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ A : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) ωm (A w)) →
      (∀ t : ℝ≥0,
        μ[fun w => (genLimit α x (ξ w) (ζ w) ωm).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
          fun w => (A w {ℓ | leafBirthTime α x (ξ w) (ζ w) ℓ ≤ t}).toReal +
            (popSum α x (ξ w) (ζ w) ωm t).toReal) ∧
      (0 ≤ α →
        (∀ᵐ w ∂μ, A w {ℓ | leafBirthTime α x (ξ w) (ζ w) ℓ < ⊤} = 0) ∧
        (∀ p : ℝ, 0 < p → p < ωp / ωm →
          ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, ∫⁻ w, popSum α x (ξ w) (ζ w) ωm t ^ p ∂μ ≤ C) ∧
        ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => popSum α x (ξ w) (ζ w) ωm t) atTop
          (𝓝 (genLimit α x (ξ w) (ζ w) ωm)))

end Statements

/-! ## The compared theorems -/

/-- Companion statement: cell systems exist. -/
theorem existsCellDriving : ExistsCellDriving := by
  sorry

/-- Companion statement: the shifted characteristics exist. -/
theorem existsShift : ExistsShift := by
  sorry

/-- Companion statement: under Cramér's hypothesis, the intrinsic area measure exists. -/
theorem existsAreaMeasure : ExistsAreaMeasure := by
  sorry

/-- **Theorem 3.3** (`T1`), the many-to-one formula. -/
theorem theorem3_3 : Theorem3_3 := by
  sorry

/-- **Corollary 3.5** (`C3`): the martingales `M⁺` and `M⁻`, and the asymptotics of their means. -/
theorem corollary3_5 : Corollary3_5 := by
  sorry

/-- **Theorem 3.7** (`T3`): the intrinsic area and the terminal value of `M⁻`. -/
theorem theorem3_7 : Theorem3_7 := by
  sorry

end GrowthFragmentationMartingales
