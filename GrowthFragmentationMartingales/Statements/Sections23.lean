/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Population
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Statements of Sections 2 and 3

Lemma 2.1 (`Lphi+`), Proposition 2.2 (`P0`), Lemma 2.3 (`L5'`), Lemma 3.2 (`L6`), Theorem 3.3
(`T1`), Lemma 3.4 (`L1`), Corollary 3.5 (`C3`), Lemma 3.6 (`L12`), Theorem 3.7 (`T3`), with two
companion statements: the existence of cell systems and of the intrinsic area measure.

Each statement quantifies over every probability space carrying the random objects, whose laws are
fixed by `IsDriver` and `IsCellDriving`. Real conditional expectations are taken of the real
values of `[0, ∞]`-valued variables that are integrable.

Departures from the paper (provisional decisions P2–P4 of the plan): the cut-off convention for
`Ψ`; `ω₋ > 0` in Cramér's hypothesis; non-lattice spines in the asymptotics of Corollary 3.5(ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The Lévy measure `Π(dy) = e^{ω y} (Λ(dy) + Λ̃(dy))` of Lemma 2.1, with `Λ̃` the image of
`𝟙_{y < 0} Λ(dy)` by `y ↦ ln(1 - e^y)`. -/
noncomputable def tiltedLevy (c : Characteristics) (ω : ℝ) : Measure ℝ :=
  (c.levy + (c.levy.restrict (Iio 0)).map fun y => Real.log (1 - Real.exp y)).withDensity
    fun y => ENNReal.ofReal (Real.exp (ω * y))

/-- `c'` has Laplace exponent `q ↦ κ(q + ω)`, the cumulant shifted at `ω` (`Φ⁺` for `ω = ω₊`,
`Φ⁻` for `ω = ω₋`). -/
def Characteristics.IsShiftOf (c' c : Characteristics) (ω : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → c'.Psi q = c.kappa (q + ω)

/-- The value at `t` of `|Δ₋ X|^ω` summed over the negative jumps up to time `t`, `0 < s ≤ t`. -/
noncomputable def jumpPowerSum (X : Path) (ω : ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : ℝ≥0,
    open Classical in
    if 0 < s ∧ (s : ℝ≥0∞) ≤ t ∧ 0 < negJump X s then ENNReal.ofReal (negJump X s ^ ω) else 0

/-- `X(t)^ω`, with `X(t)^ω = 0` after the death of `X`. -/
noncomputable def alivePow (X : Path) (ω : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  open Classical in
  if 0 < X t then ENNReal.ofReal (X t ^ ω) else 0

/-- The natural filtration `σ(X(s) : s ≤ t)` of a random path `X`. -/
@[instance_reducible]
noncomputable def pathFiltration {Ω : Type*} (X : Ω → Path) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω => X ω s) inferInstance

/-! ## Companion statements: existence -/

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

/-! ## Section 2 -/

/-- **Lemma 2.1** (`Lphi+`). (i) `Φ⁺(q) = κ(q + ω₊)` is the Laplace exponent, in the form of
`eqpsi`, of characteristics with killing rate `0`, Gaussian coefficient `σ²` and Lévy measure
`Π(dy) = e^{ω₊ y}(Λ(dy) + Λ̃(dy))`. (ii) `Φ⁺(0) = 0`, `(Φ⁺)'(0) = κ'(ω₊) > 0`, and the Lévy
process `η⁺` with exponent `Φ⁺` is never killed and drifts to `+∞`. -/
def Lemma2_1 : Prop :=
  ∀ (c : Characteristics) (ωp : ℝ), c.IsAdmissible ωp →
    ∃ c' : Characteristics, c'.killing = 0 ∧ c'.sigmaSq = c.sigmaSq ∧
      c'.levy = tiltedLevy c ωp ∧ c'.IsShiftOf c ωp ∧ c'.Psi 0 = 0 ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt c.kappaReal d ωp ∧
        HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (η : Ω → Path) (ζ : Ω → ℝ≥0∞),
        IsDriver c' η ζ μ → ∀ᵐ ω ∂μ, ζ ω = ⊤ ∧ Tendsto (η ω) atTop atTop

/-- **Proposition 2.2** (`P0`). For a root `ω` of `κ` and `x > 0`, the process
`X(t)^ω + ∑_{0 < s ≤ t, s < ζ} |Δ₋X(s)|^ω` is a uniformly integrable martingale under `P_x`, with
terminal value `∑_{0 < s < ζ} |Δ₋X(s)|^ω`: the terminal value is integrable, and its conditional
expectation given `σ(X(s) : s ≤ t)` is the value at `t`. -/
def Proposition2_2 : Prop :=
  ∀ (c : Characteristics) (ωp α ω x : ℝ), c.IsAdmissible ωp → c.IsRoot ω → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞),
      IsDriver c ξ ζ μ →
      let X : Ω → Path := fun ω' => cellProcess α x (ξ ω') (ζ ω')
      (∫⁻ ω', jumpPowerSum (X ω') ω ⊤ ∂μ < ∞) ∧
        ∀ t : ℝ≥0, (fun ω' => (alivePow (X ω') ω t + jumpPowerSum (X ω') ω t).toReal) =ᵐ[μ]
          μ[fun ω' => (jumpPowerSum (X ω') ω ⊤).toReal | pathFiltration X t]

/-- **Lemma 2.3** (`L5'`), under Cramér's hypothesis. (i) `𝓜⁻(1) ∈ L^{ω₊/ω₋}(𝒫_x)`. (ii) If
the cell process is not geometric, `𝒫_x(𝓜⁻(∞) > t) ∼ C t^{-ω₊/ω₋}` for some `C > 0`, and
`𝓜⁻(∞) ∈ L^r` if and only if `r < ω₊/ω₋` (`r > 0`). -/
def Lemma2_3 : Prop :=
  ∀ (c : Characteristics) (ωp ωm α x : ℝ), c.IsAdmissible ωp → c.IsLowerRoot ωm ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      (∫⁻ ω, genMartingale α x (ξ ω) (ζ ω) ωm 1 ^ (ωp / ωm) ∂μ < ∞) ∧
      (¬ IsLatticeProcess (fun ω => ξ ω []) μ →
        (∃ C : ℝ, 0 < C ∧ Tendsto
          (fun t : ℝ => (μ {ω | ENNReal.ofReal t < genLimit α x (ξ ω) (ζ ω) ωm}).toReal /
            t ^ (-(ωp / ωm))) atTop (𝓝 C)) ∧
        ∀ r : ℝ, 0 < r →
          ((∫⁻ ω, genLimit α x (ξ ω) (ζ ω) ωm ^ r ∂μ < ∞) ↔ r < ωp / ωm))

/-! ## Section 3 -/

/-- **Lemma 3.2** (`L6`), the branching property of the enriched growth-fragmentation. For every
`t`, given `ℱ̄_t`, the shifted process `(X̄(t + s))_{s ≥ 0}` has the law of the union over the
cells `v` alive at time `t` of independent copies of `X̄` started from `𝒳_v(t - b_v)`, with
generations shifted by `|v|`: for every measurable functional `G` of the path and every event of
`ℱ̄_t`, the two expectations agree. The copies are driven by an independent family `(ω̄_v)` of
copies of the underlying randomness. -/
def Lemma3_2 : Prop :=
  ∀ (c : Characteristics) (ωp α x : ℝ), c.IsAdmissible ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      ∀ (t : ℝ≥0) (G : (ℝ≥0 → Measure (ℝ × ℕ)) → ℝ≥0∞), Measurable G →
        ∀ A : Set Ω, MeasurableSet[enrichedFiltration α x ξ ζ t] A →
          ∫⁻ ω in A, G (fun s => enrichedPop α x (ξ ω) (ζ ω) (t + s)) ∂μ =
            ∫⁻ ω in A, ∫⁻ ω' : Ulam → Ω,
              G (fun s => Measure.sum fun v : Ulam =>
                open Classical in
                if 0 < cellAt α x (ξ ω) (ζ ω) v t then
                  (enrichedPop α (cellAt α x (ξ ω) (ζ ω) v t) (ξ (ω' v)) (ζ (ω' v)) s).map
                    (shiftGen v.length)
                else 0) ∂(Measure.infinitePi fun _ => μ) ∂μ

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

/-- **Lemma 3.4** (`L1`). (i) For the cell process `X` with characteristics `(Ψ, α)`, `q > 0` and
`x > 0`: `∫_0^∞ E_x[X(t)^{q + α}] dt = -x^q / Ψ(q)` if `Ψ(q) < 0`, and `∞` otherwise. (ii)
Conversely, a measurable sub-Markovian transition kernel `ϱ` on `(0, ∞)` which is self-similar
(`⟨ϱ_t(x, ·), f⟩ = ⟨ϱ_{t x^α}(1, ·), f(x ·)⟩`) and satisfies
`∫_0^∞ dt ∫ y^{q + α} ϱ_t(1, dy) = -1 / Ψ(q)` whenever `Ψ(q) < 0` is the transition kernel of
`X`. Part (ii) assumes that `Ψ(q) < 0` for some `q > 0` (without it the hypothesis on `ϱ` is
empty and the conclusion fails; the paper's proof uses it). -/
def Lemma3_4 : Prop :=
  ∀ (c : Characteristics) (α : ℝ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞),
      IsDriver c ξ ζ μ →
      (∀ q x : ℝ, 0 < q → 0 < x →
        ∫⁻ t in Ici (0 : ℝ), ∫⁻ ω, alivePow (cellProcess α x (ξ ω) (ζ ω)) (q + α) t.toNNReal ∂μ =
          open Classical in
          if c.Psi q < 0 then ENNReal.ofReal (-(x ^ q) / (c.Psi q).toReal) else ⊤) ∧
      ((∃ q : ℝ, 0 < q ∧ c.Psi q < 0) → ∀ ρ : ℝ≥0 → ℝ → Measure ℝ,
        (∀ B : Set ℝ, MeasurableSet B → Measurable fun p : ℝ≥0 × ℝ => ρ p.1 p.2 B) →
        (∀ t y, ρ t y (Iic 0) = 0 ∧ ρ t y univ ≤ 1) →
        (∀ y, 0 < y → ρ 0 y = Measure.dirac y) →
        (∀ s t : ℝ≥0, ∀ y, 0 < y → ∀ B : Set ℝ, MeasurableSet B →
          ρ (s + t) y B = ∫⁻ z, ρ t z B ∂ρ s y) →
        (∀ t : ℝ≥0, ∀ y, 0 < y → ∀ f : ℝ → ℝ≥0∞, Measurable f →
          ∫⁻ z, f z ∂ρ t y = ∫⁻ z, f (y * z) ∂ρ (t * (y ^ α).toNNReal) 1) →
        (∀ q : ℝ, 0 < q → c.Psi q < 0 →
          ∫⁻ t in Ici (0 : ℝ), ∫⁻ z, ENNReal.ofReal (z ^ (q + α)) ∂ρ t.toNNReal 1 =
            ENNReal.ofReal (-1 / (c.Psi q).toReal)) →
        ∀ (t : ℝ≥0) (y : ℝ), 0 < y →
          ρ t y = (μ.map fun ω => cellProcess α y (ξ ω) (ζ ω) t).restrict (Ioi 0))

/-- **Corollary 3.5** (`C3`), with `M^±(t) = ∑_i X_i(t)^{ω±}` and the natural filtration
`(ℱ_t)` of `X`. (i) For `α ≤ 0`, `M⁺` is a martingale; for `α > 0`, `M⁺` is a supermartingale
and `E_x[M⁺(t)] → 0`. (ii) Under Cramér's hypothesis: for `α ≥ 0`, `M⁻` is a martingale; for
`α < 0`, `M⁻` is a supermartingale and, if `η⁻` is not lattice,
`E_x[M⁻(t)] ∼ C x^{ω₊} t^{(ω₊ - ω₋)/α}` for some `C > 0`; for `α > 0`, if `η⁺` is not lattice,
`E_x[M⁺(t)] ∼ C' x^{ω₋} t^{-(ω₊ - ω₋)/α}` for some `C' > 0`; the constants do not depend on `x`. Here `η^±` is the Lévy process with
Laplace exponent `Φ^±(q) = κ(q + ω±)` (the non-lattice conditions are added to the printed
statement, decision P4). -/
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

/-- **Lemma 3.6** (`L12`). For every `t ≥ 0`, `M⁺(t) = lim_n 𝓔_x[𝓜⁺(n) | ℱ̄_t]` almost surely,
and in `L¹` when `α ≤ 0`. -/
def Lemma3_6 : Prop :=
  ∀ (c : Characteristics) (ωp α x : ℝ), c.IsAdmissible ωp → 0 < x →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ → ∀ t : ℝ≥0,
      let E : ℕ → Ω → ℝ := fun n =>
        μ[fun w => (genMartingale α x (ξ w) (ζ w) ωp n).toReal | enrichedFiltration α x ξ ζ t]
      let M : Ω → ℝ := fun w => (popSum α x (ξ w) (ζ w) ωp t).toReal
      (∀ᵐ w ∂μ, Tendsto (fun n => E n w) atTop (𝓝 (M w))) ∧
        (α ≤ 0 → Tendsto (fun n => ∫⁻ w, ‖E n w - M w‖ₑ ∂μ) atTop (𝓝 0))

/-- **Theorem 3.7** (`T3`), under Cramér's hypothesis, with `𝒜` the intrinsic area measure.
(i) For every `t ≥ 0`, `𝓔_x[𝓜⁻(∞) | ℱ̄_t] = 𝒜({ℓ : b_ℓ ≤ t}) + M⁻(t)`. (ii) If `α ≥ 0`, then
`𝒜({ℓ : b_ℓ < ∞}) = 0` almost surely, `M⁻` is bounded in `L^p` for every `p < ω₊/ω₋`, and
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

end GrowthFragmentationMartingales
