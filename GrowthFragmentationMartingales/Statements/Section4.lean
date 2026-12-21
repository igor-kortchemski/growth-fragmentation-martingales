/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import GrowthFragmentationMartingales.Statements.Sections23

/-!
# Statements of Section 4

Proposition 4.1 (`P2`), Theorem 4.2 (`T2`), Lemma 4.3 (`L8`), Corollary 4.4 (`C8`), Corollary 4.5
(`C4`), Proposition 4.6 (`P3`), Theorem 4.7 (`T9`), with companion existence statements for the
tilted laws, the marked spine drivers and the entrance law from `0`.

Departures from the paper (provisional decisions P7, P8 of the plan): the side families
`𝐗̂_{n,j}` at a change of generation are the mother after the jump with the subtrees of her later
daughters; Lemma 4.3 assumes `α < 0` and `η⁺` non-lattice, where the entrance law from `0` is defined
as the weak limit of the laws from `x > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The spine process with exponent `κ(· + ω)` is not lattice. -/
def Characteristics.SpineNonLattice (c : Characteristics) (ω : ℝ) : Prop :=
  ∀ c' : Characteristics, c'.IsShiftOf c ω →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
      IsDriver c' η ζ' ν → ¬ IsLatticeProcess η ν

/-! ## Companion statements: existence -/

/-- The tilted laws `𝒫̂⁺_x` exist, on a suitable realization of the cell system (not on every one:
`𝓜⁺` need not be uniformly integrable, so `𝒫̂⁺_x` may be singular to `𝒫_x`), simultaneously for all starting sizes `x > 0`. -/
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

/-- For `α < 0` and a non-lattice spine, the entrance law `Q⁺_0` of `Y⁺` from `0` exists. -/
def ExistsEntranceLaw : Prop :=
  ∀ (c c' : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp → α < 0 → c.SpineNonLattice ωp →
    c'.IsShiftOf c ωp →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : Ω → Path), IsEntranceLaw c' α Z μ

/-! ## Section 4.1 -/

/-- **Proposition 4.1** (`P2`). For `t ≥ 0`, measurable `f ≥ 0` (with `f(∂) = 0`) and every
`ℱ̄_t`-measurable `B ≥ 0`: `x^{ω₊} 𝓔̂⁺_x[f(𝒳̂(t)) B] = 𝓔_x[∑_i X_i(t)^{ω₊} f(X_i(t)) B]`. -/
def Proposition4_1 : Prop :=
  ∀ (c : Characteristics) (ωp α x : ℝ), c.IsAdmissible ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsTiltedLaw α x ξ ζ μ ωp P →
    ∀ (t : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
    ∀ B : Ω → ℝ≥0∞, Measurable[enrichedFiltration α x ξ ζ t] B →
      ENNReal.ofReal (x ^ ωp) *
          ∫⁻ p, (open Classical in
            if 0 < (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1 then
              f (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1 else 0) * B p.1 ∂P =
        ∫⁻ w, (∑' u : Ulam, (open Classical in
          if 0 < cellAt α x (ξ w) (ζ w) u t then
            ENNReal.ofReal (cellAt α x (ξ w) (ζ w) u t ^ ωp) * f (cellAt α x (ξ w) (ζ w) u t)
          else 0)) * B w ∂μ

/-- **Theorem 4.2** (`T2`), the spinal decomposition under `𝒫̂⁺_1`. (i) The tagged cell and its
generation `(𝒳̂(t), n_t)_{t < b_𝓛}` have the law of `(Y⁺(t), N⁺(τ⁺_t))_{t < I⁺}`. (ii) Given them,
the side growth-fragmentations `𝐗̂_{n,j}` are independent, `𝐗̂_{n,j}` with law `ℙ_x`, `x` the
absolute size of the jump `(n, j)` of `𝒳̂`: for every finite set of labels and measurable
functionals, `𝓔̂⁺_1[G ∏ H_{n,j}(𝐗̂_{n,j})] = 𝓔̂⁺_1[G ∏ 𝔼_{x_{n,j}}[H_{n,j}(𝐗)]]`, `G` a functional
of the tagged path. The side families are in the corrected form of decision P7. -/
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

/-! ## Section 4.2 -/

/-- **Lemma 4.3** (`L8`), with the hypotheses of decision P8 (`α < 0`, `η⁺` non-lattice). Under
`𝒬⁺_0`, the cell system whose Eve cell follows the entrance law `Q⁺_0` of `Y⁺` from `0` and whose
other cells evolve as `X`, `F_q(𝐗(t)) < ∞` almost surely, for every `t ≥ 0` and `q > 0` with
`κ(q) ≤ 0`. -/
def Lemma4_3 : Prop :=
  ∀ (c c' : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp → α < 0 → c.SpineNonLattice ωp →
    c'.IsShiftOf c ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Path) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsEntranceLaw c' α Z μ → IsCellDriving c ξ ζ μ →
      IndepFun Z (fun w => (ξ w, ζ w)) μ →
      ∀ (t : ℝ≥0) (q : ℝ), 0 < q → c.kappa q ≤ 0 →
        ∀ᵐ w ∂μ, popSumE α (Z w) (ξ w) (ζ w) q t < ⊤

/-- **Corollary 4.4** (`C8`). Assume `α < 0` and no positive jumps (`Λ((0, ∞)) = 0`). For `q > 0`
with `κ(q) ≤ 0`, `ℙ⁺_x` (the law of `𝐗` under `𝒫̂⁺_x`) converges to `ℙ⁺_0` (its law under `𝒬⁺_0`)
as `x → 0⁺`, in the sense of finite-dimensional distributions in `ℓ^q`: for all times
`s_1, …, s_k` and every bounded measurable `g` Lipschitz for the `ℓ^q` distance on `ℓ^q` sequences. -/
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

/-! ## Section 4.3 -/

/-- **Proposition 4.6** (`P3`), under Cramér's hypothesis, for the law `𝒫̂⁻_x` tagging a leaf
according to the intrinsic area: `𝓔_x[∑_i X_i(t)^{ω₋} f(X_i(t)) B] = x^{ω₋} 𝓔̂⁻_x[f(𝒳̂(t)) B]`
for every `ℱ̄_t`-measurable `B ≥ 0`. -/
def Proposition4_6 : Prop :=
  ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ A : Ω → Measure (ℕ → ℕ), (∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) ωm (A w)) →
    ∀ P : Measure (Ω × (ℕ → ℕ)), IsAreaTiltedLaw x μ ωm A P →
    ∀ (t : ℝ≥0) (f : ℝ → ℝ≥0∞), Measurable f →
    ∀ B : Ω → ℝ≥0∞, Measurable[enrichedFiltration α x ξ ζ t] B →
      ∫⁻ w, (∑' u : Ulam, (open Classical in
          if 0 < cellAt α x (ξ w) (ζ w) u t then
            ENNReal.ofReal (cellAt α x (ξ w) (ζ w) u t ^ ωm) * f (cellAt α x (ξ w) (ζ w) u t)
          else 0)) * B w ∂μ =
        ENNReal.ofReal (x ^ ωm) *
          ∫⁻ p, (open Classical in
            if 0 < (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1 then
              f (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1 else 0) * B p.1 ∂P

/-- **Theorem 4.7** (`T9`), the spinal decomposition under `𝒫̂⁻_1`, with `(Y⁻, N⁻)` built from the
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

end GrowthFragmentationMartingales
