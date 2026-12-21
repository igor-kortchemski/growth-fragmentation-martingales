/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import GrowthFragmentationMartingales.Statements.Section4
public import GrowthFragmentationMartingales.Statements.Section5
public import PlanarMapsGrowthFragmentations.Defs.Skorokhod
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Statements of Section 6

Proposition 6.1 (`prop:equivtaille`), Proposition 6.3 (`prop:peelinggenerallaw`), Proposition 6.4
(`prop:martingales`), Proposition 6.6 (`prop:scalingll`), Corollary 6.7 (`cor:area`) and
Theorem 6.8 (`thm:GF`), with companion statements: the partition functions are finite and the laws
are probability measures, the weight sequence `eq:explicite` belongs to the class, the infinite
Boltzmann maps, exhaustive peeling algorithms and positive stable laws exist.

Common conventions (see `GrowthFragmentationMartingales.Defs.Maps`):
* The weight sequences are those of the provisional decision P10 (`IsWeightClass`), in place of the
  printed "admissible, critical and non-generic, with `q_k ∼ c γ^{k-1} k^{-θ-1}`".
* `ℙ^{(ℓ)}_∞` is any law `μ` with `IsInfiniteBoltzmann q ℓ μ` (the local limit of `ℙ^{(ℓ)}` conditioned
  on `N` vertices, `N → ∞`); `ExistsInfiniteBoltzmann` says there is one.
* Perimeters are `2ℓ` with `ℓ ≥ 1`: the vertex map (perimeter `0`) is only present through
  `W^{(0)} = 1`.
* The growth-fragmentation with cumulant `κ_θ` is built from the unkilled characteristics in locally
  largest form with cumulant `κ_θ` on `(θ, 2θ + 1)` (Proposition 5.2(iv)); its Eve cell is the
  self-similar Markov process `X_θ` with characteristics `(Ψ_θ, α)`, and `Y^±_θ` are the cell
  processes with characteristics `(Φ^±, α)`, `Φ^± = κ_θ(ω_± + ·)`, `ω₋ = θ + 1/2`, `ω₊ = θ + 3/2`
  (identified with the stable process conditioned to stay positive, resp. to die continuously at
  `0`, by Proposition 5.2(iv)). Laws are fixed by quantifying over every probability space carrying
  the drivers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Asymptotics
open PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- `cL` is the characteristics of the Eve cell of the growth-fragmentation with cumulant `κ_θ`, in
locally largest form: unkilled, with Lévy measure carried by `[-log 2, ∞)`, and `κ = κ_θ` on
`(θ, 2θ + 1)`. -/
def IsKappaThetaCell (θ : ℝ) (cL : Characteristics) : Prop :=
  cL.killing = 0 ∧ cL.levy (Iio (-Real.log 2)) = 0 ∧
    ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)

/-- The constant `c₀` of Proposition 6.1:
`c₀ = (2 |Γ(-1/(θ + 1/2))|)^{-1} (2 γ cos(π(θ + 1)) Γ(θ + 3/2) / (c √π))^{1/(θ + 1/2)}`. -/
noncomputable def c0Const (c γ θ : ℝ) : ℝ :=
  1 / (2 * |Real.Gamma (-(1 / (θ + 1 / 2)))|) *
    (2 * γ * Real.cos (Real.pi * (θ + 1)) * Real.Gamma (θ + 3 / 2) / (c * √Real.pi)) ^
      (1 / (θ + 1 / 2))

/-- `ρ` is the law of the positive `β`-stable variable `𝔖_•(β)`:
`E[e^{-s 𝔖_•(β)}] = exp(-(Γ(1 + 1/β) s)^β)` for `s ≥ 0`. -/
def IsPositiveStable (β : ℝ) (ρ : Measure ℝ) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ (Iic 0) = 0 ∧
    ∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-(s * x)) ∂ρ = Real.exp (-((Real.Gamma (1 + 1 / β) * s) ^ β))

/-! ## Companion statements -/

/-- For the weight sequences of the class, the partition functions `W^{(ℓ)}` and `W^{(ℓ)}_•` are
finite and `W^{(ℓ)} > 0`, so that `ℙ^{(ℓ)}` and `ℙ^{(ℓ)}_•` are probability measures (`ℓ ≥ 1`). -/
def WeightClassNondegenerate : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → ∀ ℓ : ℕ, 1 ≤ ℓ →
    0 < partWfull q ℓ ∧ partWfull q ℓ < ⊤ ∧ partWpt q ℓ < ⊤ ∧
      IsProbabilityMeasure (boltzmannLaw q ℓ) ∧ IsProbabilityMeasure (pointedBoltzmannLaw q ℓ)

/-- The weight sequence `eq:explicite` belongs to the class, with its constants `c` and `γ`, for
every `1/2 < θ < 3/2`. -/
def ExplicitWeightInClass : Prop :=
  ∀ θ ∈ Ioo (1 / 2 : ℝ) (3 / 2), IsWeightClass (explicitWeight θ) (explicitC θ) (explicitGamma θ) θ

/-- The infinite Boltzmann map `ℙ^{(ℓ)}_∞` exists. -/
def ExistsInfiniteBoltzmann : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ μ : Measure BMap, IsInfiniteBoltzmann q ℓ μ

/-- There is a peeling algorithm that never stops while a hole remains. -/
def ExistsExhaustiveAlgorithm : Prop := ∃ A : EdgePeelingAlgorithm, A.IsExhaustive

/-- The positive `β`-stable law with Laplace transform `exp(-(Γ(1 + 1/β) s)^β)` exists, `0 < β < 1`. -/
def ExistsPositiveStable : Prop := ∀ β ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure ℝ, IsPositiveStable β ρ

/-- The characteristics of the growth-fragmentation with cumulant `κ_θ`, in locally largest form,
exist for every `1/2 < θ ≤ 3/2` (a consequence of Proposition 5.2(iv)). -/
def ExistsKappaThetaCell : Prop :=
  ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∃ cL : Characteristics, IsKappaThetaCell θ cL

/-! ## Section 6.1 -/

/-- **Proposition 6.1** (`prop:equivtaille`). For every fixed `ℓ ≥ 1`,
`W^{(ℓ)}_n ∼ c₀ h↑(ℓ) γ^{-ℓ} n^{-4(θ+1)/(2θ+1)}` as `n → ∞`.

Departures: the weight sequences are those of decision P10 (`IsWeightClass`) instead of the printed
class. `W^{(ℓ)}_n ∈ [0, ∞]` is read through `toReal`; the equivalence with a positive sequence
forces it to be finite for large `n`. `h↑(ℓ) = ∑_{j < ℓ} h↘(j)`, the function determined by the
relation `h↘(ℓ) = h↑(ℓ + 1) - h↑(ℓ)`, `h↑(0) = 0`, of the paper. -/
def Proposition6_1 : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → ∀ ℓ : ℕ, 1 ≤ ℓ →
    (fun n : ℕ => (partW q ℓ n).toReal) ~[atTop]
      fun n => c0Const c γ θ * hUp ℓ * γ ^ (-(ℓ : ℤ)) * (n : ℝ) ^ (-(4 * (θ + 1) / (2 * θ + 1)))

/-! ## Section 6.3 -/

/-- **Proposition 6.3** (`prop:peelinggenerallaw`). Fix a peeling algorithm, `ℓ ≥ 1`, `n ≥ 0`, and a
map with holes `e = 𝔢_n(m₀)` obtained after `n` peeling steps in some finite map `m₀` of perimeter `2ℓ`,
with holes of half-perimeters `ℓ_1, …, ℓ_k`. Then
* `ℙ^{(ℓ)}(𝔢_n = e) = w̃(e) ∏ W^{(ℓ_i)} / W^{(ℓ)}` and
  `ℙ^{(ℓ)}_•(𝔢_n = e) = (|e| + ∑ f↘(ℓ_j)) ℙ^{(ℓ)}(𝔢_n = e) / f↘(ℓ)` (`eq:peellaw1`);
* `ℙ^{(ℓ)}_∞(𝔢_n = e) = (∑ f↑(ℓ_j)) ℙ^{(ℓ)}(𝔢_n = e) / f↑(ℓ)` (`eq:peellaw2`);
* (i) under `ℙ^{(ℓ)}`, given `𝔢_n = e`, the maps filling the holes are independent with laws
  `ℙ^{(ℓ_i)}`;
* (ii) under `ℙ^{(ℓ)}_•`, given `𝔢_n = e` and that `v_•` is not an internal vertex of `e`, the index
  `J` of the hole containing `v_•` has probability proportional to `f↘(ℓ_J)`, and given `J` the
  fillings are independent with laws `ℙ^{(ℓ_i)}`, `i ≠ J`, the `J`-th one being pointed at `v_•`
  with law `ℙ^{(ℓ_J)}_•`;
* (iii) the same under `ℙ^{(ℓ)}_∞`, with `J` the index of the hole filled with an infinite map,
  probability proportional to `f↑(ℓ_J)` and law `ℙ^{(ℓ_J)}_∞` for the `J`-th filling.

Departures: weight class of decision P10; `ℙ^{(ℓ)}_∞` is characterized as the local limit. The event
`𝔢_n = e` is the isomorphism of maps with holes (`WithHoles.Same`, which also matches the order of
the holes and their distinguished darts). The conditional statements are written in the equivalent
joint form, and the random index `J` of (ii), (iii) is the index of the hole that contains `v_•`,
resp. that is filled with an infinite map, so that the joint law of `J` and of the fillings is
given; the events `B'` on pointed maps are invariant under isomorphism. `U k` is the law
`ℙ^{(k)}_∞`. -/
def Proposition6_3 : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ →
  ∀ (A : EdgePeelingAlgorithm) (ℓ n : ℕ) (m₀ : BMap), Finite m₀.Dart → 1 ≤ ℓ → m₀.perimeter = 2 * ℓ →
    let e := A.explore m₀ n
    let K := e.holes.length
    let L : Fin K → ℕ := fun i => e.holes[i].length / 2
    let S : Set BMap := {m | e.Same (A.explore m n)}
    let Sp : Set PMap := {p | e.Same (A.explore p.map n)}
    boltzmannLaw q ℓ S = tildeWeight q e / partWfull q ℓ * ∏ i, partWfull q (L i) ∧
    pointedBoltzmannLaw q ℓ Sp =
      ENNReal.ofReal ((internalVertices e + ∑ j, fDown q γ (L j)) / fDown q γ ℓ) *
        boltzmannLaw q ℓ S ∧
    (∀ B : ℕ → Set BMap, (∀ i, MeasurableSet (B i)) →
      boltzmannLaw q ℓ {m | e.Same (A.explore m n) ∧ HolesFilledIn (A.explore m n) B ∅} =
        boltzmannLaw q ℓ S * ∏ i, boltzmannLaw q (L i) (B i)) ∧
    (∀ B : ℕ → Set BMap, (∀ i, MeasurableSet (B i)) → ∀ (B' : Set PMap), PMap.IsIsoInvariant B' → ∀ j : Fin K,
      pointedBoltzmannLaw q ℓ {p | e.Same (A.explore p.map n) ∧
          (∀ cy, (A.explore p.map n).holes[(j : ℕ)]? = some cy → p.pt ∈ fillingVertices cy ∧
            ∃ p' ∈ B', IsPointedFilling cy p'.map.toRootedMap p'.pt p.pt) ∧
          HolesFilledIn (A.explore p.map n) B {(j : ℕ)}} =
        pointedBoltzmannLaw q ℓ
            {p | e.Same (A.explore p.map n) ∧ p.pt ∉ internalVertexSet (A.explore p.map n)} *
          ENNReal.ofReal (fDown q γ (L j) / ∑ i, fDown q γ (L i)) * pointedBoltzmannLaw q (L j) B' *
          ∏ i, if i = j then 1 else boltzmannLaw q (L i) (B i)) ∧
    ∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
      U ℓ S = ENNReal.ofReal ((∑ j, fUp q γ (L j)) / fUp q γ ℓ) * boltzmannLaw q ℓ S ∧
      ∀ B : ℕ → Set BMap, (∀ i, MeasurableSet (B i)) → ∀ j : Fin K,
        U ℓ {m | e.Same (A.explore m n) ∧
            (∀ cy, (A.explore m n).holes[(j : ℕ)]? = some cy → (m.toRootedMap.inside cy).Infinite) ∧
            HolesFilledIn (A.explore m n) B ∅} =
          U ℓ S * ENNReal.ofReal (fUp q γ (L j) / ∑ i, fUp q γ (L i)) *
            ∏ i, if i = j then U (L i) (B i) else boltzmannLaw q (L i) (B i)

/-- **Proposition 6.4** (`prop:martingales`). Under `ℙ^{(ℓ)}`, for every peeling algorithm, the cycle
martingale `f↑(𝓵(n))` and the area martingale `|𝔢_n| + f↘(𝓵(n))` are nonnegative
`(ℱ_n)`-martingales; the number of vertices `|m|` is integrable and the area martingale is
`E[|m| | ℱ_n]` (it is closed). If the algorithm never stops while a hole remains, the cycle
martingale converges almost surely to `0` and is not uniformly integrable.

Departures: decision P9 — the last two conclusions assume that `𝒜(e) ≠ †` whenever `e` has a hole
(they fail for the algorithm that stops at once); the initial half-perimeter is `ℓ ≥ 1`. Weight
class of decision P10. `f↑`, `f↘` are those of the paper, `h↑(ℓ)/(W^{(ℓ)} γ^ℓ)` and
`h↘(ℓ)/(W^{(ℓ)} γ^ℓ)`. -/
def Proposition6_4 : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ →
  ∀ (A : EdgePeelingAlgorithm) (ℓ : ℕ), 1 ≤ ℓ →
    let μ := boltzmannLaw q ℓ
    let V : BMap → ℝ := fun m => (Nat.card m.Vertex : ℝ)
    (∀ n m, 0 ≤ A.cycleMart q γ n m) ∧ Martingale (A.cycleMart q γ) A.filtration μ ∧
    (∀ n m, 0 ≤ A.areaMart q γ n m) ∧ Martingale (A.areaMart q γ) A.filtration μ ∧
    Integrable V μ ∧ (∀ n, A.areaMart q γ n =ᵐ[μ] μ[V | A.filtration n]) ∧
    (A.IsExhaustive →
      (∀ᵐ m ∂μ, Tendsto (fun n => A.cycleMart q γ n m) atTop (𝓝 0)) ∧
        ¬ UniformIntegrable (A.cycleMart q γ) 1 μ)

/-! ## Section 6.4 -/

/-- **Proposition 6.6** (`prop:scalingll`). Fix a peeling algorithm with `𝒜(e) ≠ †` whenever `e` has
a hole. With `𝖼_q = π c / (Γ(1 + θ) cos((1 + θ) π))`, in distribution for `J₁` on `D(ℝ₊, ℝ)`, as
`ℓ → ∞`:
* under `ℙ^{(ℓ)}_∞`, `(ℓ^{-1} P_∞(⌊ℓ^θ t⌋))_t → (Y⁺_θ(𝖼_q t))_t`;
* under `ℙ^{(ℓ)}`, `(ℓ^{-1} P_*(⌊ℓ^θ t⌋))_t → (X_θ^{(-θ)}(𝖼_q t))_t`;
* under `ℙ^{(ℓ)}_•`, `(ℓ^{-1} P_•(⌊ℓ^θ t⌋))_t → (Y⁻_θ(𝖼_q t))_t`.
The limits start from `1`, with self-similarity index `α = -θ`.

Departures: weight class of decision P10 instead of the printed hypotheses. `Y^±_θ` are the cell
processes with characteristics `(Φ^±, -θ)` (Proposition 5.2(iv) identifies them with the stable
process conditioned to stay positive, resp. to die continuously at `0`). Equal perimeters in the
definition of `𝒞_*` are resolved by taking the first new cycle; the cemetery `†` has half-perimeter
`0`. -/
def Proposition6_6 : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ →
  ∀ cL : Characteristics, IsKappaThetaCell θ cL →
  ∀ cp cm : Characteristics, cp.IsShiftOf cL (θ + 3 / 2) → cm.IsShiftOf cL (θ + 1 / 2) →
  ∀ A : EdgePeelingAlgorithm, A.IsExhaustive →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞),
    IsDriver cL ξ ζ μ →
  ∀ (Ωp : Type) [MeasurableSpace Ωp] (μp : Measure Ωp) (ηp : Ωp → Path) (ζp : Ωp → ℝ≥0∞),
    IsDriver cp ηp ζp μp →
  ∀ (Ωm : Type) [MeasurableSpace Ωm] (μm : Measure Ωm) (ηm : Ωm → Path) (ζm : Ωm → ℝ≥0∞),
    IsDriver cm ηm ζm μm →
    let s : ℕ → ℝ≥0 → ℕ := fun ℓ t => ⌊(ℓ : ℝ) ^ θ * t⌋₊
    let τ : ℝ≥0 → ℝ≥0 := fun t => Real.toNNReal (cq c θ * t)
    (∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
      TendstoInLaw atTop U (fun ℓ m t => (A.perimInf m (s ℓ t) : ℝ) / ℓ) μp
        fun w t => cellProcess (-θ) 1 (ηp w) (ζp w) (τ t)) ∧
    TendstoInLaw atTop (boltzmannLaw q) (fun ℓ m t => (A.perimLargest m (s ℓ t) : ℝ) / ℓ) μ
      (fun w t => cellProcess (-θ) 1 (ξ w) (ζ w) (τ t)) ∧
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun ℓ p t => (A.perimPointed p (s ℓ t) : ℝ) / ℓ) μm
      fun w t => cellProcess (-θ) 1 (ηm w) (ζm w) (τ t)

/-- **Corollary 6.7** (`cor:area`). Fix `θ ∈ (1/2, 3/2]`. The intrinsic area `𝓜⁻_θ(∞)` of a
growth-fragmentation with cumulant function `κ_θ`, started from `1`, has the law of
`𝔖(1/(θ + 1/2))`, the variable `𝔖_•(1/(θ + 1/2))` biased by `x ↦ 1/x`: for every measurable
`g : [0, ∞] → [0, ∞]`, `E[g(𝓜⁻(∞))] = E[g(𝔖_•) / 𝔖_•]`.

Departures: the statement covers every characteristics whose cumulant is `κ_θ` on `(θ, 2θ + 1)`
(as printed: the law of the growth-fragmentation only depends on its cumulant and on `α`, Remark
`rem:lawM`) and every self-similarity index `α`; the intrinsic area is the terminal value `𝓜⁻(∞)` of the genealogical martingale at `ω₋ = θ + 1/2`. The
equality in law is written in `[0, ∞]`, so it includes `𝓜⁻(∞) < ∞` almost surely. -/
def Corollary6_7 : Prop :=
  ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∀ cL : Characteristics,
    (∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)) →
  ∀ (α : ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving cL ξ ζ μ →
  ∀ ρ : Measure ℝ, IsPositiveStable (1 / (θ + 1 / 2)) ρ →
  ∀ g : ℝ≥0∞ → ℝ≥0∞, Measurable g →
    ∫⁻ w, g (genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)) ∂μ =
      ∫⁻ x, g (ENNReal.ofReal x) * ENNReal.ofReal (1 / x) ∂ρ

/-! ## Section 6.5 -/

/-- **Theorem 6.8** (`thm:GF`, slicing at heights). Let `1 < θ < 3/2`, `𝐋(r)` the half-perimeters of
the cycles of `Ball†_r(m)`, ranked in nonincreasing order with multiplicity, and `𝐗_θ^{(1-θ)}` the
growth-fragmentation with cumulant `κ_θ` and self-similarity index `1 - θ` started from `1`. Then, in
distribution for `J₁` on the càdlàg processes with values in `ℓ↓_{θ + 3/2}`, as `ℓ → ∞`,
`(ℓ^{-1} 𝐋(ℓ^{θ-1} t))_t → (𝐗_θ^{(1-θ)}(2 𝖼_q t / 𝖺_q))_t`, under `ℙ^{(ℓ)}_∞` with the limit
under `ℙ⁺_1`, under `ℙ^{(ℓ)}` with the limit under `ℙ_1`, and under `ℙ^{(ℓ)}_•` with the limit under
`ℙ⁻_1`. Moreover the series defining `𝖺_q` converges, and `𝐗_θ^{(1-θ)}(t) ∈ ℓ↓_{θ+3/2}` for all `t`
almost surely, under the three laws.

Here `ℙ⁺_1` is the law of the growth-fragmentation under `𝒫̂⁺_1` (tilted by the root `ω₊ = θ + 3/2`)
and `ℙ⁻_1` its law under `𝒫̂⁻_1` (tilted by the intrinsic area, `ω₋ = θ + 1/2`).

Departures: the time speed is `2 𝖼_q / 𝖺_q` instead of the printed `𝖼_q / 𝖺_q` (decision P11).
`Ball†_r` is defined (its definition is missing from the print) as in decision P11: at `⌊r⌋`, the
faces at dual distance at most `⌊r⌋` from the root face, every edge whose two incident faces are
both at distance `⌊r⌋` being cut, all holes kept; at radius `0` it is the root face, seen as a simple
face. Weight class of decision P10. The finiteness of the `𝖺_q` series and the summability of the
limits are added as conclusions, which guard the junk values. -/
def Theorem6_8 : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
  ∀ cL : Characteristics, IsKappaThetaCell θ cL →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving cL ξ ζ μ →
    let α : ℝ := 1 - θ
    let speed : ℝ := 2 * cq c θ / aq q γ
    let X : Ω → ℝ≥0 → EllDec (θ + 3 / 2) := fun w t =>
      rankFamily (θ + 3 / 2) fun u : Ulam => cellAt α 1 (ξ w) (ζ w) u (Real.toNNReal (speed * t))
    let L : (ℓ : ℕ) → BMap → ℝ≥0 → EllDec (θ + 3 / 2) := fun ℓ m t =>
      rankFamily (θ + 3 / 2) fun cy : dualBallCycles m.toRootedMap ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ =>
        (cy.1.ncard : ℝ) / 2 / ℓ
    let Summ : Ω → Prop := fun w => ∀ t, popSum α 1 (ξ w) (ζ w) (θ + 3 / 2) t < ⊤
    aqSeries q γ < ⊤ ∧
    ((∀ᵐ w ∂μ, Summ w) ∧ TendstoInLaw atTop (boltzmannLaw q) L μ X) ∧
    (∀ P : Measure (Ω × (ℕ → ℕ)), IsTiltedLaw α 1 ξ ζ μ (θ + 3 / 2) P →
      (∀ᵐ p ∂P, Summ p.1) ∧
      ∀ U : ℕ → Measure BMap, (∀ k, 1 ≤ k → IsInfiniteBoltzmann q k (U k)) →
        TendstoInLaw atTop U L P fun p t => X p.1 t) ∧
    ∀ Ar : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
      (∀ᵐ p ∂P, Summ p.1) ∧
      TendstoInLaw atTop (pointedBoltzmannLaw q) (fun ℓ p t => L ℓ p.map t) P fun p t => X p.1 t

end GrowthFragmentationMartingales
