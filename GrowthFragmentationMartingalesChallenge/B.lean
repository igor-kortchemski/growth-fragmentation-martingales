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

/-!
# Martingales in self-similar growth-fragmentations: spinal decompositions, entrance and extinction

Theorem 4.2 (`T2`, the spinal decomposition under `𝒫̂⁺_1`), Corollary 4.4 (`C8`, the entrance from
`0`), Corollary 4.5 (`C4`, the tail of the extinction time) and Theorem 4.7 (`T9`, the spinal
decomposition under `𝒫̂⁻_1`) of the paper of J. Bertoin, T. Budd, N. Curien and I. Kortchemski
(Probab. Theory Related Fields 172(3), 663–724, 2018; arXiv:1605.00581), restated with Mathlib only,
with companion statements which show that the hypotheses can be met: cell systems, the shifted
characteristics, the tilted laws
`𝒫̂⁺_x`, the marked spine drivers, the intrinsic area measure, the laws `𝒫̂⁻_x` and the entrance law
from `0` exist.

Each statement quantifies over every probability space carrying the random objects, whose laws are
fixed by `IsDriver`, `IsCellDriving`, `IsMarkedDriver`, `IsTiltedLaw`, `IsAreaTiltedLaw` and
`IsEntranceLaw`. Departures from the paper: the cut-off convention for `Ψ` (`Characteristics`),
`ω₋ > 0` in Cramér's hypothesis (`IsLowerRoot`); in Theorems 4.2 and 4.7, the jumps of the tagged
cell are labelled by absolute size (`taggedJumpSize`, `labelRank`), and the side family born at a
change of generation is the mother after the jump with the subtrees of her later daughters
(`sideFamily`); the entrance law from `0` is built for `α < 0` and a non-lattice spine as the weak
limit of the laws from `x > 0`.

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

/-- `𝒢_n = σ(𝒳_u : |u| ≤ n)`, the sigma-field generated by the cells of generation at most `n`,
in the cell system driven by `(ξ, ζ)`. -/
@[instance_reducible]
noncomputable def genFiltration {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (u : Ulam) (_ : u.length ≤ n), ⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun ω => cell α x (ξ ω) (ζ ω) u t) inferInstance

end DefsCellSystem

/-! ## The growth-fragmentation and the intrinsic area measure -/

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

/-- Under Cramér's hypothesis, the intrinsic area measure exists. -/
def ExistsAreaMeasure : Prop :=
  ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      ∃ A : Ω → Measure (ℕ → ℕ), Measurable A ∧ ∀ᵐ ω ∂μ, IsAreaMeasure α x (ξ ω) (ζ ω) ωm (A ω)

end DefsShift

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

/-- `∫_{(-∞, 0)} (1 - e^y)^p Λ(dy) = ∫ e^{p y} Λ̃(dy)`, with `Λ̃` the image of `𝟙_{y < 0} Λ` by
`y ↦ ln(1 - e^y)`: for `p = q + ω` this is the rate of the marked jumps of `η`. -/
noncomputable def Characteristics.daughterIntegral (c : Characteristics) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ p) ∂c.levy

/-- `(η, N)` is the Lévy process `η` with Laplace exponent `Φ(q) = κ(q + ω)` together with the
number `N(t)` of its marked jumps up to time `t`, the jumps coming from the image `Λ̃` of the
negative jumps of the cells (`∫_{y < 0} (1 - e^y)^p Λ(dy) = ∫ e^{p y} Λ̃(dy)`, `Λ̃` the image of
`𝟙_{y < 0} Λ` by `y ↦ ln(1 - e^y)`): the pair has independent increments, and for `s ≤ t`, `q ≥ 0` with
`κ(q + ω) < ∞` and `z ∈ [0, 1]`,
`E[e^{q (η(t) - η(s))} z^{N(t) - N(s)}] = exp((t - s)(Φ(q) + (z - 1) ∫_{y < 0} (1 - e^y)^{q + ω} Λ(dy)))`.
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

/-- The `i`-th largest atom (`i = 0, 1, …`, with multiplicity) of a point measure `m` on `(0, ∞)`:
`sup {y > 0 : m([y, ∞)) > i}`, and `0` if there is none. -/
noncomputable def rankedAtom (m : Measure ℝ) (i : ℕ) : ℝ :=
  sSup ({y | 0 < y ∧ (i : ℝ≥0∞) < m (Ici y)} ∪ {0})

/-- The discounted size `e^{-s} |Δ₋ e(s)|` of the negative jump of the Eve path `e` at `s`, by which
the daughters of the Eve cell are ranked in the system with Eve path `e`. -/
noncomputable def discountedJump (e : Path) (s : ℝ≥0) : ℝ := Real.exp (-(s : ℝ)) * negJump e s

/-- The rank-`j` time of the Eve jumps for the discounted ranking; `∞` if there is none. -/
noncomputable def eveJumpTime (e : Path) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : 0 < discountedJump e t ∧
      {s | discountedJump e t < discountedJump e s ∨
        (discountedJump e s = discountedJump e t ∧ t < s)}.encard = j), (t : ℝ≥0∞)

/-- The cell system whose Eve cell has the given path `e` (which may grow indefinitely): the
daughters of the Eve cell are born at its negative jumps, ranked by decreasing values of
`e^{-s} |Δ₋ e(s)|` (then decreasing time); all other cells are as in `cell`. -/
noncomputable def cellE (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : Ulam → Path
  | [] => e
  | [j] =>
    open Classical in
    cellProcess α (if eveJumpTime e j < ⊤ then negJump e (eveJumpTime e j).toNNReal else 0)
      (y [j]) (ζ [j])
  | j :: i :: u => cellProcess α (negJumpSize (cellE α e y ζ (i :: u)) j) (y (j :: i :: u))
      (ζ (j :: i :: u))

/-- Birth times in the system with Eve path `e`. -/
noncomputable def birthTimeE (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : Ulam → ℝ≥0∞
  | [] => 0
  | [j] => eveJumpTime e j
  | j :: i :: u => birthTimeE α e y ζ (i :: u) + negJumpTime (cellE α e y ζ (i :: u)) j

/-- The population `𝐗(t)` in the system with Eve path `e`. -/
noncomputable def popE (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    Measure ℝ :=
  Measure.sum fun u : Ulam =>
    open Classical in
    if birthTimeE α e y ζ u ≤ t ∧ 0 < cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal) then
      Measure.dirac (cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal))
    else 0

/-- `Z` has the law `Q⁺_0` (for `c' = Φ⁺`) of the entrance from `0` of the cell process with characteristics
`(c', α)`: `Z` is càdlàg, and its finite-dimensional laws are the weak limits as `x → 0⁺` of those of
the cell process started from `x` (driven by any driver of `c'`). -/
def IsEntranceLaw (c' : Characteristics) (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → Path)
    (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ t, Measurable fun w => Z w t) ∧ (∀ᵐ w ∂μ, IsCadlag (Z w)) ∧
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
    IsDriver c' η ζ' ν → ∀ (k : ℕ) (s : Fin k → ℝ≥0) (g : (Fin k → ℝ) → ℝ), Continuous g →
      (∃ C, ∀ z, |g z| ≤ C) →
      Tendsto (fun x => ∫ w', g (fun i => cellProcess α x (η w') (ζ' w') (s i)) ∂ν) (𝓝[>] 0)
        (𝓝 (∫ w, g (fun i => Z w (s i)) ∂μ))

/-- The extinction time `ϵ = inf {t ≥ 0 : 𝐗(t) = 0}` of the growth-fragmentation. -/
noncomputable def extinctionTime (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : ∀ u, ¬ 0 < cellAt α x y ζ u t), (t : ℝ≥0∞)

/-- The distance `(∑_i |a_i - b_i|^q)^{min(1, 1/q)}` on sequences, a metric on `ℓ^q` for `q > 0`. -/
noncomputable def lqDist (q : ℝ) (a b : ℕ → ℝ) : ℝ :=
  (∑' i, |a i - b i| ^ q) ^ min 1 (1 / q)

end DefsSpine

/-! ## The statements -/

section Statements

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- The spine process with exponent `κ(· + ω)` is not lattice. -/
def Characteristics.SpineNonLattice (c : Characteristics) (ω : ℝ) : Prop :=
  ∀ c' : Characteristics, c'.IsShiftOf c ω →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
      IsDriver c' η ζ' ν → ¬ IsLatticeProcess η ν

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

/-- Companion existence statement: for `α < 0` and a non-lattice spine, the entrance law `Q⁺_0` of
`Y⁺` from `0` exists (the construction of Section 4.2 before Lemma 4.3, which then gives
`F_q(𝐗(t)) < ∞` under it). -/
def ExistsEntranceLaw : Prop :=
  ∀ (c c' : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp → α < 0 → c.SpineNonLattice ωp →
    c'.IsShiftOf c ωp →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : Ω → Path), IsEntranceLaw c' α Z μ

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

/-- **Corollary 4.4** (`C8`). Assume `α < 0` and no positive jumps (`Λ((0, ∞)) = 0`). For `q > 0`
with `κ(q) ≤ 0`, `ℙ⁺_x` (the law of `𝐗` under `𝒫̂⁺_x`) converges to `ℙ⁺_0` (its law under `𝒬⁺_0`)
as `x → 0⁺`, in the sense of finite-dimensional distributions in `ℓ^q`: for all times
`s_1, …, s_k` and every function `g` of the `k` ranked sequences that is bounded, measurable and
Lipschitz for the maximum of the `ℓ^q` distances. The limit is the population `popE` of the cell
system with Eve path `Z ∼ Q⁺_0` and independent drivers. -/
def Corollary4_4 : Prop :=
  ∀ (c c' : Characteristics) (ωp α q : ℝ), c.IsAdmissible ωp → α < 0 → c.levy (Ioi 0) = 0 →
    0 < q → c.kappa q ≤ 0 → c'.IsShiftOf c ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ P : ℝ → Measure (Ω × (ℕ → ℕ)), (∀ x, 0 < x → IsTiltedLaw α x ξ ζ μ ωp (P x)) →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) (Z : Ω₀ → Path) (ξ₀ : Ω₀ → Ulam → Path)
      (ζ₀ : Ω₀ → Ulam → ℝ≥0∞), IsEntranceLaw c' α Z μ₀ → IsCellDriving c ξ₀ ζ₀ μ₀ →
      IndepFun Z (fun w => (ξ₀ w, ζ₀ w)) μ₀ →
    ∀ (k : ℕ) (s : Fin k → ℝ≥0) (g : (Fin k → ℕ → ℝ) → ℝ), Measurable g →
      (∃ C, ∀ a, |g a| ≤ C) →
      (∃ L, ∀ a b, (∀ i, Summable fun n => |a i n| ^ q) → (∀ i, Summable fun n => |b i n| ^ q) →
        |g a - g b| ≤ L * ⨆ i, lqDist q (a i) (b i)) →
      Tendsto (fun x => ∫ p, g (fun i => rankedAtom (pop α x (ξ p.1) (ζ p.1) (s i))) ∂P x)
        (𝓝[>] 0)
        (𝓝 (∫ w, g (fun i => rankedAtom (popE α (Z w) (ξ₀ w) (ζ₀ w) (s i))) ∂μ₀))

/-- **Corollary 4.5** (`C4`). Assume `α < 0` and `Λ((0, ∞)) = 0`. Then
`ℙ_1(ϵ > t) ≍ t^{ω₊/α}`: the ratio stays between two positive constants for large `t`. -/
def Corollary4_5 : Prop :=
  ∀ (c : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp → α < 0 → c.levy (Ioi 0) = 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop,
        a * t ^ (ωp / α) ≤ (μ {w | ENNReal.ofReal t < extinctionTime α 1 (ξ w) (ζ w)}).toReal ∧
        (μ {w | ENNReal.ofReal t < extinctionTime α 1 (ξ w) (ζ w)}).toReal ≤ b * t ^ (ωp / α)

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

end Statements

/-! ## The compared theorems -/

/-- Companion statement: cell systems exist. -/
theorem existsCellDriving : ExistsCellDriving := by
  sorry

/-- Companion statement: the shifted characteristics exist. -/
theorem existsShift : ExistsShift := by
  sorry

/-- Companion statement: the tilted laws `𝒫̂⁺_x` exist on a suitable realization. -/
theorem existsTiltedLaw : ExistsTiltedLaw := by
  sorry

/-- Companion statement: the marked spine drivers exist. -/
theorem existsMarkedDriver : ExistsMarkedDriver := by
  sorry

/-- Companion statement: under Cramér's hypothesis, the intrinsic area measure exists. -/
theorem existsAreaMeasure : ExistsAreaMeasure := by
  sorry

/-- Companion statement: the laws `𝒫̂⁻_x` exist. -/
theorem existsAreaTiltedLaw : ExistsAreaTiltedLaw := by
  sorry

/-- Companion statement: the entrance law from `0` exists. -/
theorem existsEntranceLaw : ExistsEntranceLaw := by
  sorry

/-- **Theorem 4.2** (`T2`), the spinal decomposition under `𝒫̂⁺_1`. -/
theorem theorem4_2 : Theorem4_2 := by
  sorry

/-- **Corollary 4.4** (`C8`), the entrance from `0`. -/
theorem corollary4_4 : Corollary4_4 := by
  sorry

/-- **Corollary 4.5** (`C4`), the tail of the extinction time. -/
theorem corollary4_5 : Corollary4_5 := by
  sorry

/-- **Theorem 4.7** (`T9`), the spinal decomposition under `𝒫̂⁻_1`. -/
theorem theorem4_7 : Theorem4_7 := by
  sorry

end GrowthFragmentationMartingales
