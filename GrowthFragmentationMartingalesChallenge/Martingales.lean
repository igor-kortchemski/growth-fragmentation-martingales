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

/-!
# Martingales, spinal decompositions and the stable family

Theorems 3.3 (`T1`), 3.7 (`T3`), 4.2 (`T2`), 4.7 (`T9`) and 5.1 (`thm:kappaphi`),
Corollaries 3.5 (`C3`) and 6.7 (`cor:area`), and Proposition 5.2 (`prop:hyper`) of J. Bertoin,
T. Budd, N. Curien and I. Kortchemski are restated with Mathlib only. The companion statements
provide the existence results for the objects in these statements.

The definitions use the cut-off convention for `Ψ` and require `ω₋ > 0` in Cramér's hypothesis.
Corollary 3.5(ii) assumes non-lattice spines, with constants independent of `x`. Theorems 4.2 and
4.7 label jumps of the tagged cell by absolute size and use the corrected side families; their
conditional forms add that the jump sizes are functions of the tagged path.
Theorem 5.1 uses half the mass at `-log 2` and starts analytic continuation from a positive-width
germ, with analyticity on `(min(w, 2), ∞)`. Proposition 5.2 assumes a hypergeometric exponent on
its moment domain and uses the `h`-transform of the killed stable process up to a time constant.
Corollary 6.7 applies to every self-similarity index and states equality in law in `[0, ∞]`.

Each `sorry` is a deliberate proof hole filled by the Solution.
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

/-- `𝒢_n = σ(𝒳_u : |u| ≤ n)`, the sigma-field generated by the cells of generation at most `n`,
in the cell system driven by `(ξ, ζ)`. -/
@[instance_reducible]
noncomputable def genFiltration {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (u : Ulam) (_ : u.length ≤ n), ⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun ω => cell α x (ξ ω) (ζ ω) u t) inferInstance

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
/-! ## Many-to-one and intrinsic martingales -/

section Statements
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
/-- `c'` has Laplace exponent `q ↦ κ(q + ω)`, the cumulant shifted at `ω` (`Φ⁺` for `ω = ω₊`,
`Φ⁻` for `ω = ω₋`). -/
def Characteristics.IsShiftOf (c' c : Characteristics) (ω : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → c'.Psi q = c.kappa (q + ω)

/-- Independent drivers exist: every characteristics `c` has independent drivers indexed by `𝕌`.
Nothing is claimed on the ranking of the negative jumps of the cells built from them. -/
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
/-! ## Tilted laws, the tagged cell and the spine -/

section DefsSpine
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
/-- `P̂` is a measure on `Ω × ∂𝕌` which agrees with the tilted law `𝒫̂_x` of the cell system driven
by `(ξ, ζ)` under `μ` and a tagged leaf (tilted by the genealogical martingale of the root `ω`) on
`𝒢_n ⊗ {𝓛(n+1) = v}`: for every `n`, every event `Γ` of `𝒢_n` and every `v` of generation `n + 1`,
`𝒫̂_x(Γ ∩ {𝓛(n+1) = v}) = x^{-ω} 𝓔_x[𝒳_v(0)^ω ; Γ]`. -/
def IsTiltedLaw {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) (ω : ℝ) (P : Measure (Ω × (ℕ → ℕ))) : Prop :=
  ∀ (n : ℕ) (Γ : Set Ω), MeasurableSet[genFiltration α x ξ ζ n] Γ → ∀ v : Ulam, v.length = n + 1 →
    P (Γ ×ˢ {ℓ | leafAncestor ℓ (n + 1) = v}) =
      ENNReal.ofReal (x ^ (-ω)) *
        ∫⁻ w in Γ, (open Classical in
          if 0 < cell α x (ξ w) (ζ w) v 0 then ENNReal.ofReal (cell α x (ξ w) (ζ w) v 0 ^ ω)
          else 0) ∂μ

/-- `P̂` is the law `𝒫̂⁻_x` on `Ω × ∂𝕌`: for every event `Γ` and measurable set of leaves `B`,
`𝒫̂⁻_x(Γ × B) = x^{-ω₋} 𝓔_x[𝒜(B) ; Γ]`, with `𝒜` the intrinsic area measure. -/
def IsAreaTiltedLaw {Ω : Type*} [MeasurableSpace Ω] (x : ℝ) (μ : Measure Ω) (ωm : ℝ)
    (A : Ω → Measure (ℕ → ℕ)) (P : Measure (Ω × (ℕ → ℕ))) : Prop :=
  ∀ (Γ : Set Ω), MeasurableSet Γ → ∀ B : Set (ℕ → ℕ), MeasurableSet B →
    P (Γ ×ˢ B) = ENNReal.ofReal (x ^ (-ωm)) * ∫⁻ w in Γ, A w B ∂μ

variable (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
/-- `n_t`: the generation of the tagged cell at time `t`, the `n` with
`b_{ℓ(n)} ≤ t < b_{ℓ(n+1)}` (meaningful for `t < b_ℓ`). -/
noncomputable def taggedGen (ℓ : ℕ → ℕ) (t : ℝ≥0) : ℕ :=
  sSup {n | birthTime α x y ζ (leafAncestor ℓ n) ≤ t}

/-- The tagged cell and its generation, `(𝒳̂(t), n_t)` for `t < b_ℓ`, and `(0, 0)` (the
cemetery) for `t ≥ b_ℓ`. -/
noncomputable def taggedPath (ℓ : ℕ → ℕ) (t : ℝ≥0) : ℝ × ℕ :=
  open Classical in
  if (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ then
    (cellAt α x y ζ (leafAncestor ℓ (taggedGen α x y ζ ℓ t)) t, taggedGen α x y ζ ℓ t)
  else (0, 0)

/-- The daughters `k` of `ℓ(n)` born no later than `ℓ(n+1)`: their births are the negative jumps of
the tagged cell while its generation is `n`, the last one included. -/
def labelSet (ℓ : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {k | negJumpTime (cell α x y ζ (leafAncestor ℓ n)) k ≤
    negJumpTime (cell α x y ζ (leafAncestor ℓ n)) (ℓ n)}

/-- The absolute size of the negative jump of the tagged cell at which the daughter `k` of `ℓ(n)` is
born: the size of the daughter, or, if `k = ℓ(n)` (the tagged cell passes to its daughter), the
size of the mother just after the jump. -/
noncomputable def taggedJumpSize (ℓ : ℕ → ℕ) (n k : ℕ) : ℝ :=
  open Classical in
  if k = ℓ n then
    cell α x y ζ (leafAncestor ℓ n) (negJumpTime (cell α x y ζ (leafAncestor ℓ n)) k).toNNReal
  else negJumpSize (cell α x y ζ (leafAncestor ℓ n)) k

/-- The rank of the jump of the tagged cell at the birth of the daughter `k` among its jumps in
generation `n`: the number of those jumps of larger absolute size, or of equal size and later. -/
noncomputable def labelRank (ℓ : ℕ → ℕ) (n k : ℕ) : ℕ∞ :=
  {k' ∈ labelSet α x y ζ ℓ n |
    taggedJumpSize α x y ζ ℓ n k < taggedJumpSize α x y ζ ℓ n k' ∨
      (taggedJumpSize α x y ζ ℓ n k' = taggedJumpSize α x y ζ ℓ n k ∧
        negJumpTime (cell α x y ζ (leafAncestor ℓ n)) k <
          negJumpTime (cell α x y ζ (leafAncestor ℓ n)) k')}.encard

/-- The daughter of `ℓ(n)` born at the jump of label `(n, j)` (`j = 0, 1, …`; the paper starts at
`1`): the jumps of the tagged cell in generation `n` are ranked by decreasing absolute size
(`taggedJumpSize`) and then decreasing time. `none` if there is no such jump. -/
noncomputable def labelDaughter (ℓ : ℕ → ℕ) (n j : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ k ∈ labelSet α x y ζ ℓ n, labelRank α x y ζ ℓ n k = j then some h.choose else none

/-- The cells `v` in the subtree of `u` (`u` included), alive at time `t` of the whole system, as a
point measure of their sizes. -/
noncomputable def subtreePop (u : Ulam) (t : ℝ≥0) : Measure ℝ :=
  Measure.sum fun v : {v : Ulam // u <:+ v} =>
    open Classical in
    if 0 < cellAt α x y ζ v t then Measure.dirac (cellAt α x y ζ v t) else 0

/-- The side growth-fragmentation `𝐗̂_{n,j}(t)` generated by the negative jump of label `(n, j)` of
the tagged cell, at time `t` after that jump: for a jump that gives birth to a daughter `u` other
than `ℓ(n+1)`, the population of the subtree of `u`; for the jump at which the tagged cell passes
from `ℓ(n)` to `ℓ(n+1)`, at time `s = b_{ℓ(n+1)}`, the mother `ℓ(n)` after the jump together with
the subtrees of her daughters born after `s`. The zero measure (the cemetery) if the jump does not
exist. -/
noncomputable def sideFamily (ℓ : ℕ → ℕ) (n j : ℕ) (t : ℝ≥0) : Measure ℝ :=
  match labelDaughter α x y ζ ℓ n j with
  | none => 0
  | some k =>
    open Classical in
    if k = ℓ n then
      let u := leafAncestor ℓ n
      let s := (birthTime α x y ζ (leafAncestor ℓ (n + 1))).toNNReal
      (if 0 < cellAt α x y ζ u (s + t) then Measure.dirac (cellAt α x y ζ u (s + t)) else 0) +
        Measure.sum fun k' : {k' : ℕ // (s : ℝ≥0∞) < birthTime α x y ζ (k' :: u)} =>
          subtreePop α x y ζ (k'.1 :: u) (s + t)
    else
      subtreePop α x y ζ (k :: leafAncestor ℓ n)
        ((birthTime α x y ζ (k :: leafAncestor ℓ n)).toNNReal + t)

/-- The absolute size of the negative jump of label `(n, j)` of the tagged cell: the size of the
daughter born, or, at the jump where the generation increases, the size of the mother just after
the jump. `0` if there is no such jump. -/
noncomputable def labelJumpSize (ℓ : ℕ → ℕ) (n j : ℕ) : ℝ :=
  match labelDaughter α x y ζ ℓ n j with
  | none => 0
  | some k => taggedJumpSize α x y ζ ℓ n k

/-- Let `Λ̃` be the image of `Λ` restricted to negative jumps under `x ↦ y = log(1 - e^x)`.
Then `daughterIntegral p = ∫_{x < 0} (1 - e^x)^p Λ(dx) = ∫ e^{p y} Λ̃(dy)`.
For a root `ω` of `κ`, the marked jumps have intensity measure `M_ω(dy) = e^{ω y} Λ̃(dy)`.
Its Laplace transform at `q ≥ 0` is `daughterIntegral (q + ω) = ∫ e^{q y} M_ω(dy)`.
At `q = 0` this gives the rate of the counting process `N`, namely `daughterIntegral ω`. -/
noncomputable def Characteristics.daughterIntegral (c : Characteristics) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ p) ∂c.levy

/-- For a root `ω` of `κ`, the Lévy process `η` has Laplace exponent `Φ(q) = κ(q + ω)` and
`N(t)` counts its marked jumps up to time `t`. Their intensity measure is `e^{ω y} Λ̃(dy)`,
where `Λ̃` is the image of `Λ` restricted to `x < 0` under `x ↦ y = log(1 - e^x)`.
The pair has independent increments. For `s ≤ t`, `q ≥ 0` with `κ(q + ω) < ∞` and `z ∈ [0, 1]`,
`E[e^{q (η(t) - η(s))} z^{N(t) - N(s)}] = exp((t - s)(Φ(q) + (z - 1) ∫ e^{q y} e^{ω y} Λ̃(dy)))`.
-/
structure IsMarkedDriver (c : Characteristics) (ω : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (η : Ω → Path) (N : Ω → ℝ≥0 → ℕ) (ν : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  measurable : ∀ t, Measurable fun w => η w t
  measurable_count : ∀ t, Measurable fun w => N w t
  cadlag : ∀ w, IsCadlag (η w)
  zero : ∀ w, η w 0 = 0
  count_zero : ∀ w, N w 0 = 0
  count_mono : ∀ w, Monotone (N w)
  count_cadlag : ∀ w, IsCadlag fun t => (N w t : ℝ)
  indep : HasIndepIncrements (fun t w => (η w t, (N w t : ℝ))) ν
  transform : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q → c.kappa (q + ω) ≠ ⊤ → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
    ∫ w, Real.exp (q * (η w t - η w s)) * z ^ (N w t - N w s) ∂ν =
      Real.exp (((t : ℝ) - s) *
        ((c.kappa (q + ω)).toReal + (z - 1) * (c.daughterIntegral (q + ω)).toReal))

/-- The Lamperti time change `τ_t = inf {r ≥ 0 : ∫_0^{r ∧ ζ} e^{-α y(s)} ds > t}`. -/
noncomputable def lampertiTime (α : ℝ) (y : Path) (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 :=
  sInf {r | (t : ℝ≥0∞) < lampertiClock α y ζ r}

/-- The spine path `(Y(t), N(τ_t))` for `t < I = ∫_0^∞ e^{-α η(s)} ds`, and `(0, 0)` afterwards, with
`Y` the Lamperti transform of `η` started from `1`. -/
noncomputable def spinePath (α : ℝ) (η : Path) (N : ℝ≥0 → ℕ) (t : ℝ≥0) : ℝ × ℕ :=
  open Classical in
  if (t : ℝ≥0∞) < lampertiTotal α η ⊤ then (cellProcess α 1 η ⊤ t, N (lampertiTime α η ⊤ t))
  else (0, 0)
end DefsSpine
/-! ## Spinal decompositions -/

section Statements
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
/-- The tilted laws `𝒫̂⁺_x` exist, on a suitable realization of the cell system (not on every one:
`𝓜⁺` need not be uniformly integrable, so `𝒫̂⁺_x` may be singular to `𝒫_x`), simultaneously for all
starting sizes `x > 0`. -/
def ExistsTiltedLaw : Prop :=
  ∀ (c : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ ∧ ∀ x : ℝ, 0 < x →
      ∃ P : Measure (Ω × (ℕ → ℕ)), IsProbabilityMeasure P ∧ IsTiltedLaw α x ξ ζ μ ωp P

/-- The marked spine drivers exist, at `ω₊` and at a lower root `ω₋`. -/
def ExistsMarkedDriver : Prop :=
  ∀ (c : Characteristics) (ωp ω : ℝ), c.IsAdmissible ωp → (ω = ωp ∨ c.IsLowerRoot ω ωp) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (η : Ω → Path) (N : Ω → ℝ≥0 → ℕ),
      IsMarkedDriver c ω η N ν

/-- Under Cramér's hypothesis, the law `𝒫̂⁻_x` tagging a leaf according to the intrinsic area
exists, for every measurable area measure. -/
def ExistsAreaTiltedLaw : Prop :=
  ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ A : Ω → Measure (ℕ → ℕ), Measurable A → (∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) ωm (A w)) →
      ∃ P : Measure (Ω × (ℕ → ℕ)), IsProbabilityMeasure P ∧ IsAreaTiltedLaw x μ ωm A P

/-- **Theorem 4.2** (`T2`), the spinal decomposition under `𝒫̂⁺_1`. (i) The tagged cell and its
generation `(𝒳̂(t), n_t)_{t < b_𝓛}` have the law of `(Y⁺(t), N⁺(τ⁺_t))_{t < I⁺}`. (ii) Given them,
the side growth-fragmentations `𝐗̂_{n,j}` are independent, `𝐗̂_{n,j}` with law `ℙ_x`, `x` the
absolute size of the jump `(n, j)` of `𝒳̂`: for every finite set of labels and measurable
functionals, `𝓔̂⁺_1[G ∏ H_{n,j}(𝐗̂_{n,j})] = 𝓔̂⁺_1[G ∏ 𝔼_{x_{n,j}}[H_{n,j}(𝐗)]]`, `G` a functional
of the tagged path. The side families are in the corrected form of `sideFamily`. -/
def Theorem4_2 : Prop :=
  ∀ (c : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsTiltedLaw α 1 ξ ζ μ ωp P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (N : Ω' → ℝ≥0 → ℕ),
      IsMarkedDriver c ωp η N ν →
      (∀ G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞, Measurable G →
        ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P = ∫⁻ w, G (spinePath α (η w) (N w)) ∂ν) ∧
      ∀ (S : Finset (ℕ × ℕ)) (G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞), Measurable G →
      ∀ H : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞, (∀ l, Measurable (H l)) →
        ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) *
            ∏ l ∈ S, H l (sideFamily α 1 (ξ p.1) (ζ p.1) p.2 l.1 l.2) ∂P =
          ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) *
            ∏ l ∈ S, ∫⁻ w, H l (pop α (labelJumpSize α 1 (ξ p.1) (ζ p.1) p.2 l.1 l.2) (ξ w) (ζ w))
              ∂μ ∂P

/-- **Theorem 4.7** (`T9`), under Cramér's hypothesis, the spinal decomposition under `𝒫̂⁻_1`
(`𝒜` the intrinsic area measure), with `(Y⁻, N⁻)` built from the
marked Lévy process `η⁻` of exponent `Φ⁻(q) = κ(q + ω₋)`; same form as Theorem 4.2. -/
def Theorem4_7 : Prop :=
  ∀ (c : Characteristics) (ωp ωm α : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ A : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) ωm (A w)) →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsAreaTiltedLaw 1 μ ωm A P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (N : Ω' → ℝ≥0 → ℕ),
      IsMarkedDriver c ωm η N ν →
      (∀ G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞, Measurable G →
        ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P = ∫⁻ w, G (spinePath α (η w) (N w)) ∂ν) ∧
      ∀ (S : Finset (ℕ × ℕ)) (G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞), Measurable G →
      ∀ H : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞, (∀ l, Measurable (H l)) →
        ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) *
            ∏ l ∈ S, H l (sideFamily α 1 (ξ p.1) (ζ p.1) p.2 l.1 l.2) ∂P =
          ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) *
            ∏ l ∈ S, ∫⁻ w, H l (pop α (labelJumpSize α 1 (ξ p.1) (ζ p.1) p.2 l.1 l.2) (ξ w) (ζ w))
              ∂μ ∂P

/-- Under `P`, for the cell system driven by `(ξ, ζ)` and started from `x`: there are measurable
functions `J l` of the tagged path, one for each label `l = (n, j)`, such that almost surely the
jump of label `l` has size `J l` of the tagged path, and conditionally on the tagged path the side
families are independent, the one of label `l` having the law of the growth-fragmentation started
from `J l` of the tagged path. The conditional statement is tested by nonnegative measurable
functions `G` of the tagged path and `H l` of finitely many side families; the mean over the
growth-fragmentation is taken under `μ`. -/
def SideFamiliesCondIndep {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) (P : Measure (Ω × (ℕ → ℕ))) : Prop :=
  ∃ J : ℕ × ℕ → (ℝ≥0 → ℝ × ℕ) → ℝ, (∀ l, Measurable (J l)) ∧
    (∀ l, ∀ᵐ p ∂P, labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2 =
      J l (taggedPath α x (ξ p.1) (ζ p.1) p.2)) ∧
    ∀ (S : Finset (ℕ × ℕ)) (G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞), Measurable G →
    ∀ H : ℕ × ℕ → (ℝ≥0 → Measure ℝ) → ℝ≥0∞, (∀ l, Measurable (H l)) →
      ∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
          ∏ l ∈ S, H l (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2) ∂P =
        ∫⁻ p, G (taggedPath α x (ξ p.1) (ζ p.1) p.2) *
          ∏ l ∈ S, ∫⁻ w, H l (pop α (J l (taggedPath α x (ξ p.1) (ζ p.1) p.2)) (ξ w) (ζ w))
            ∂μ ∂P

/-- **Theorem 4.2(ii)**, conditional form: under `𝒫̂⁺_1`, conditionally on the tagged cell and its
generation, the side families are independent, each started from the size of its jump, which is a
function of the tagged path. -/
def Theorem4_2Conditional : Prop :=
  ∀ (c : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsTiltedLaw α 1 ξ ζ μ ωp P →
      SideFamiliesCondIndep α 1 ξ ζ μ P

/-- **Theorem 4.7(ii)**, conditional form: the same under `𝒫̂⁻_1`. -/
def Theorem4_7Conditional : Prop :=
  ∀ (c : Characteristics) (ωp ωm α : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ A : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) ωm (A w)) →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsAreaTiltedLaw 1 μ ωm A P →
      SideFamiliesCondIndep α 1 ξ ζ μ P
end Statements
/-! ## Cumulant characterization and the stable family -/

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
/-! ## The law of the intrinsic area -/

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

set_option warn.sorry false
/-- Companion statement: independent drivers indexed by `𝕌` exist for every characteristics. -/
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

/-- Companion statement: the tilted laws `𝒫̂⁺_x` exist on a suitable realization. -/
theorem existsTiltedLaw : ExistsTiltedLaw := by
  sorry

/-- Companion statement: the marked spine drivers exist. -/
theorem existsMarkedDriver : ExistsMarkedDriver := by
  sorry

/-- Companion statement: the laws `𝒫̂⁻_x` exist. -/
theorem existsAreaTiltedLaw : ExistsAreaTiltedLaw := by
  sorry

/-- **Theorem 4.2** (`T2`), the spinal decomposition under `𝒫̂⁺_1`. -/
theorem theorem4_2 : Theorem4_2 := by
  sorry

/-- **Theorem 4.7** (`T9`), the spinal decomposition under `𝒫̂⁻_1`. -/
theorem theorem4_7 : Theorem4_7 := by
  sorry

/-- **Theorem 4.2(ii)**, conditional form: the jump sizes are functions of the tagged path. -/
theorem theorem4_2_conditional : Theorem4_2Conditional := by
  sorry

/-- **Theorem 4.7(ii)**, conditional form: the jump sizes are functions of the tagged path. -/
theorem theorem4_7_conditional : Theorem4_7Conditional := by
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
