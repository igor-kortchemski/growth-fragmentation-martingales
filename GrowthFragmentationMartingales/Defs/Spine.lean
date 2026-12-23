/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Population
public import Mathlib.Data.Nat.Nth

/-!
# Tilted laws, the tagged cell and the spinal decomposition

Section 4 of the paper.

* `IsTiltedLaw`: the law `𝒫̂_x` of a cell system together with a tagged leaf `𝓛 ∈ ∂𝕌 = ℕ^ℕ`, for a
  root `ω` (`ω₊` in Section 4.1): the cells of generation at most `n` have density
  `x^{-ω} 𝓜(n)`, and `𝓛(n+1) = v` with conditional probability `𝒳_v(0)^ω / 𝓜(n)` (`eqlam`).
* `IsAreaTiltedLaw`: the law `𝒫̂⁻_x` of Section 4.3: the cells have density `x^{-ω₋} 𝓜⁻(∞)`, and
  given the cells the leaf has the law `𝒜 / 𝓜⁻(∞)`.
* The tagged cell `𝒳̂(t)` and its generation `n_t`, before `b_𝓛`, as a path in `ℝ × ℕ`, with the
  value `(0, 0)` from `b_𝓛` on.
* `IsMarkedDriver`: the Lévy process `η` with exponent `Φ(q) = κ(q + ω)` together with the counting
  process `N` of its marked jumps with intensity measure `e^{ω y} Λ̃(dy)`. At a root `ω` of `κ`,
  `N` is a Poisson process of rate `daughterIntegral ω = -Ψ(ω)`.
* The labels `(n, j)` of the negative jumps of the tagged cell and the side families
  `𝐗̂_{n,j}`, in the corrected form (decision P7): at a jump of the tagged cell that does not change
  its generation, the subtree of the new daughter; at the jump where the generation increases from
  `u` to `ui`, the mother `u` after the jump together with the subtrees of her daughters born after
  that jump.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-! ## Tilted laws -/

/-- `P̂` is the law `𝒫̂_x` on `Ω × ∂𝕌` of the cell system driven by `(ξ, ζ)` under `μ` and a tagged
leaf, tilted by the genealogical martingale of the root `ω`: for every `n`, every event `Γ` of
`𝒢_n` and every `v` of generation `n + 1`,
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

/-! ## The tagged cell -/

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

/-- The cells `v` in the subtree of `u` (`u` included), alive at time `t`, as a point measure of
their sizes. -/
noncomputable def subtreePop (u : Ulam) (t : ℝ≥0) : Measure ℝ :=
  Measure.sum fun v : {v : Ulam // u <:+ v} =>
    open Classical in
    if 0 < cellAt α x y ζ v t then Measure.dirac (cellAt α x y ζ v t) else 0

/-- The side growth-fragmentation `𝐗̂_{n,j}(t)` generated by the negative jump of label `(n, j)` of
the tagged cell, at time `t` after that jump (decision P7): for a jump that gives birth to a
daughter `u` other than `ℓ(n+1)`, the population of the subtree of `u`; for the jump at which the
tagged cell passes from `ℓ(n)` to `ℓ(n+1)`, at time `s = b_{ℓ(n+1)}`, the mother `ℓ(n)` after the
jump together with the subtrees of her daughters born after `s`. The zero measure (the cemetery) if
the jump does not exist. -/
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

/-! ## The spine -/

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

/-! ## Entrance from `0`, ranked populations, extinction -/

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

/-- `F_q(𝐗(t))` in the system with Eve path `e`. -/
noncomputable def popSumE (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (q : ℝ)
    (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' u : Ulam,
    open Classical in
    if birthTimeE α e y ζ u ≤ t ∧ 0 < cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal) then
      ENNReal.ofReal (cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal) ^ q)
    else 0

/-- The population `𝐗(t)` in the system with Eve path `e`. -/
noncomputable def popE (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    Measure ℝ :=
  Measure.sum fun u : Ulam =>
    open Classical in
    if birthTimeE α e y ζ u ≤ t ∧ 0 < cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal) then
      Measure.dirac (cellE α e y ζ u (t - (birthTimeE α e y ζ u).toNNReal))
    else 0

/-- `Z` has the law `Q_0` of the entrance from `0` of the cell process with characteristics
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

end GrowthFragmentationMartingales
