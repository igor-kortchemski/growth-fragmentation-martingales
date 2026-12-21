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
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Martingales in self-similar growth-fragmentations: peeling martingales and perimeter scaling

Proposition 6.4 (`prop:martingales`, the martingales of edge-peeling explorations of `q`-Boltzmann
maps) and Proposition 6.6 (`prop:scalingll`, the scaling limits of the perimeters of distinguished
cycles) of J. Bertoin, T. Budd, N. Curien and I. Kortchemski (Probab. Theory Related Fields 172(3),
663–724, 2018; arXiv:1605.00581), restated with Mathlib only, with companion statements showing
that the hypotheses can be met. Departures from the paper: the weight sequences are those of
`IsWeightClass`; `ℙ^{(ℓ)}_∞` is any local limit `IsInfiniteBoltzmann`; perimeters are `2ℓ`, `ℓ ≥ 1`;
in Proposition 6.4 the last two conclusions assume an exhaustive algorithm; the limits of
Proposition 6.6 are the cell processes of the cumulant `κ_θ` (`IsKappaThetaCell`), in the cut-off
convention for `Ψ`. The definitions of the namespace `PlanarMapsGrowthFragmentations` (from
arXiv:1507.02265) are restated here. Each `sorry` stands for a proof to be given in the Solution.
-/

@[expose] public section

set_option autoImplicit false

/-! Lean names the proof of `Nat.AtLeastTwo` behind a numeral `2, 3, …` as `X._proof_1`. The
theorems below state these proofs under the names that the Solution elaboration assigns, so that
this file and its Solution elaborate every statement identically. They change no statement; the
linter option below only silences the warning on their names. -/
set_option linter.auxLemma false

namespace GrowthFragmentationMartingales

/-! ## Characteristics, `Ψ` and `κ` -/

section DefsCharacteristics

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

-- Only a spelling: the Solution's instance `NormedSpace ℝ ℝ` of the integral in `Psi`.
attribute [local instance high] NormedField.toNormedSpace

theorem Characteristics.Psi._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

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

/-- The cumulant `κ(q) = Ψ(q) + ∫_{(-∞, 0)} (1 - e^y)^q Λ(dy)`, in `(-∞, ∞]` for `q ≥ 0`. -/
noncomputable def kappa (q : ℝ) : EReal :=
  c.Psi q + ((∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy : ℝ≥0∞) : EReal)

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

section DefsKappaTheta

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal

theorem Characteristics.IsLocallyLargestRep._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

attribute [local instance high] Characteristics.IsLocallyLargestRep._proof_1

/-- The cumulant `κ_θ(q) = cos(π(q - θ))/π · Γ(q - θ) Γ(1 + 2θ - q)` on `θ < q < 2θ + 1` (the
printed `cos(π(q-θ))/sin(π(q-2θ)) · Γ(q-θ)/Γ(q-2θ)`, by the reflection formula). -/
noncomputable def kappaTheta (θ q : ℝ) : ℝ :=
  Real.cos (π * (q - θ)) / π * Real.Gamma (q - θ) * Real.Gamma (1 + 2 * θ - q)

end DefsKappaTheta

end GrowthFragmentationMartingales

/-! ## Rooted maps and maps with holes (restated from arXiv:1507.02265) -/

namespace PlanarMapsGrowthFragmentations

section DefsRootedMaps

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- A rooted map, finite or infinite: connected, with finite vertex degrees. -/
structure RootedMap where
  /-- The darts, or oriented edges. -/
  Dart : Type
  /-- The same edge with the opposite orientation. -/
  edge : Equiv.Perm Dart
  /-- The next dart clockwise around the origin. -/
  vertex : Equiv.Perm Dart
  /-- The root edge, which is oriented. -/
  root : Dart
  edge_edge : ∀ d, edge (edge d) = d
  edge_ne : ∀ d, edge d ≠ d
  connected : ∀ d, ∃ g ∈ Subgroup.closure {edge, vertex}, g root = d
  locallyFinite : ∀ d, {e | vertex.SameCycle d e}.Finite

namespace RootedMap

variable (T : RootedMap)

/-- The next dart along the face on the left. -/
def face : Equiv.Perm T.Dart := T.edge.trans T.vertex

/-- The vertices: the orbits of `vertex`. -/
def Vertex : Type := Quotient (Equiv.Perm.SameCycle.setoid T.vertex)

/-- The edges: the orbits of `edge`. -/
def Edge : Type := Quotient (Equiv.Perm.SameCycle.setoid T.edge)

/-- The faces: the orbits of `face`. -/
def Face : Type := Quotient (Equiv.Perm.SameCycle.setoid T.face)

variable {T} in
/-- The origin of a dart. -/
def origin (d : T.Dart) : T.Vertex := Quotient.mk _ d

variable {T} in
/-- The end of a dart. -/
def target (d : T.Dart) : T.Vertex := origin (T.edge d)

variable {T} in
/-- The face on the left of a dart. -/
def leftFace (d : T.Dart) : T.Face := Quotient.mk _ d

/-- The graph of `T`, without its loops and multiplicities. -/
def graph : SimpleGraph T.Vertex :=
  SimpleGraph.fromRel fun x y => ∃ d : T.Dart, origin d = x ∧ target d = y

/-- `T` and `T'` agree up to distance `r` from the root: a bijection between the darts at distance
at most `r` preserves the root, the order around the vertices and the edges. -/
def AgreeUpTo (r : ℕ) (T T' : RootedMap) : Prop :=
  let near (T : RootedMap) : Set T.Dart := {d | T.graph.dist (origin T.root) (origin d) ≤ r}
  ∃ f : T.Dart → T'.Dart, BijOn f (near T) (near T') ∧ f T.root = T'.root ∧
    (∀ d ∈ near T, f (T.vertex d) = T'.vertex (f d)) ∧
    ∀ d ∈ near T, ∀ e ∈ near T, T.edge d = e ↔ T'.edge (f d) = f e

/-- A finite map is planar if `V + F = E + 2`. -/
def IsFinitePlanar : Prop :=
  Finite T.Dart ∧ Nat.card T.Vertex + Nat.card T.Face = Nat.card T.Edge + 2

/-- A map is planar if for every `r` it agrees up to distance `r` with a finite planar map. -/
def IsPlanar : Prop := ∀ r, ∃ T' : RootedMap, T'.IsFinitePlanar ∧ AgreeUpTo r T T'

/-- The external face: the face on the right of the root edge. -/
def externalFace : T.Face := leftFace (T.edge T.root)

/-- The length of the external face; `0` if it is infinite. -/
noncomputable def perimeter : ℕ := {d : T.Dart | leftFace d = T.externalFace}.ncard

/-- The darts of the external face followed from the root, with the external face on their right. -/
noncomputable def boundary : List T.Dart :=
  List.iterate (fun d => T.vertex.symm (T.edge d)) T.root T.perimeter

end RootedMap

end DefsRootedMaps

section DefsWithHoles

open MeasureTheory Set
open scoped ENNReal Classical

/-- A map with holes inside `T`: its cycles (lists of darts with the hole on their left, the first
dart distinguished) and its faces. -/
structure WithHoles (T : RootedMap) where
  /-- The cycles, each with its darts in order, the hole being on their left. -/
  holes : List (List T.Dart)
  /-- The faces, the external face included. -/
  faces : Set T.Face

namespace WithHoles

variable {T T' : RootedMap}

/-- The darts of `T` with a face of `𝐡` on their left. -/
def sides (h : WithHoles T) : Set T.Dart := {d | T.leftFace d ∈ h.faces}

/-- The boundary of `T`, with a single hole. -/
noncomputable def start (T : RootedMap) : WithHoles T := ⟨[T.boundary], {T.externalFace}⟩

/-- The list `c` up to rotation, started from its element `d`, without `d`. -/
noncomputable def after (d : T.Dart) (c : List T.Dart) : List T.Dart :=
  (c.rotate (c.idxOf d)).tail

/-- The map induced by `f` on the darts of the cycles (applied to the opposite dart). -/
def across (f : T.Dart → T'.Dart) (d : T.Dart) : T'.Dart := T'.edge (f (T.edge d))

/-- `f` is an isomorphism of maps with holes: a bijection between the sides of their faces which
preserves the root, the faces, the glued sides and the enumerated cycles. -/
structure IsIso (f : T.Dart → T'.Dart) (h : WithHoles T) (h' : WithHoles T') : Prop where
  bijOn : BijOn f h.sides h'.sides
  root : f (T.edge T.root) = T'.edge T'.root
  face : ∀ d ∈ h.sides, f (T.face d) = T'.face (f d)
  edge : ∀ d ∈ h.sides, (∀ c ∈ h.holes, T.edge d ∉ c) → f (T.edge d) = T'.edge (f d)
  holes : h'.holes = h.holes.map (List.map (across f))

/-- `𝐡 = 𝐡'` as maps with holes. -/
def Same (h : WithHoles T) (h' : WithHoles T') : Prop := ∃ f, IsIso f h h'

end WithHoles

namespace RootedMap

variable (T : RootedMap)

/-- The faces of `T` inside the hole bounded by the cycle `c`: those reached from the faces on the
left of `c` without crossing an edge of `c`. -/
def inside (c : List T.Dart) : Set T.Face :=
  {F | ∃ d ∈ c, T.edge d ∉ c ∧ Relation.ReflTransGen
    (fun F G => ∃ e, leftFace e = F ∧ leftFace (T.edge e) = G ∧ e ∉ c ∧ T.edge e ∉ c)
    (leftFace d) F}

end RootedMap

end DefsWithHoles

end PlanarMapsGrowthFragmentations

/-! ## Bipartite Boltzmann maps and edge peeling -/

namespace GrowthFragmentationMartingales

section DefsMaps

open MeasureTheory Set Filter Topology Asymptotics
open PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

/-- A rooted bipartite planar map, finite or infinite: a planar `RootedMap` whose faces are finite
and of even degree; the root face is `externalFace`, of degree the perimeter. -/
structure BMap extends RootedMap where
  planar : toRootedMap.IsPlanar
  face_finite : ∀ d, {e | toRootedMap.face.SameCycle d e}.Finite
  even_degree : ∀ d, Even (Function.minimalPeriod toRootedMap.face d)

namespace BMap

/-- Isomorphism: a bijection of darts preserving the root, the edges and the vertex rotations. -/
def Iso (m m' : BMap) : Prop :=
  ∃ f : m.Dart ≃ m'.Dart, f m.root = m'.root ∧
    ∀ d, f (m.edge d) = m'.edge (f d) ∧ f (m.vertex d) = m'.vertex (f d)

/-- Isomorphism is an equivalence relation. -/
instance isoSetoid : Setoid BMap where
  r := Iso
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, rfl, fun _ => ⟨rfl, rfl⟩⟩
      symm := by
        rintro m m' ⟨f, h0, h⟩
        refine ⟨f.symm, by rw [← h0, f.symm_apply_apply], fun d => ?_⟩
        constructor <;> apply f.injective
        · rw [(h _).1, f.apply_symm_apply, f.apply_symm_apply]
        · rw [(h _).2, f.apply_symm_apply, f.apply_symm_apply]
      trans := by
        rintro m m' m'' ⟨f, f0, hf⟩ ⟨g, g0, hg⟩
        refine ⟨f.trans g, by simp [f0, g0], fun d => ?_⟩
        simp [(hf d).1, (hf d).2, (hg (f d)).1, (hg (f d)).2] }

/-- The σ-algebra of the local topology, generated by "agrees with `m₀` up to distance `r`". -/
instance : MeasurableSpace BMap :=
  MeasurableSpace.generateFrom
    {S | ∃ (r : ℕ) (m₀ : BMap), S = {m | RootedMap.AgreeUpTo r m₀.toRootedMap m.toRootedMap}}

/-- The degree of a face. -/
noncomputable def faceDeg (m : BMap) (f : m.Face) : ℕ := {d | RootedMap.leftFace d = f}.ncard

/-- The weight `w(m) = ∏_{f ≠ root face} q_{deg(f)/2}` of a finite map. -/
noncomputable def weight (q : ℕ → ℝ≥0) (m : BMap) : ℝ≥0∞ :=
  ∏ᶠ (f : m.Face) (_ : f ≠ m.externalFace), ((q (m.faceDeg f / 2) : ℝ≥0) : ℝ≥0∞)

end BMap

/-- A pointed map `(m, v)`, with the discrete σ-algebra. -/
structure PMap where
  /-- The map. -/
  map : BMap
  /-- The distinguished vertex `v_•`. -/
  pt : map.Vertex

instance : MeasurableSpace PMap := ⊤

/-- `𝖬𝖺𝗉^{(ℓ)}_n`: the finite maps of perimeter `2ℓ` with `n` vertices, up to isomorphism. -/
def mapClasses (ℓ n : ℕ) : Set (Quotient BMap.isoSetoid) :=
  Quotient.mk _ '' {m | Finite m.Dart ∧ m.perimeter = 2 * ℓ ∧ Nat.card m.Vertex = n}

/-- `W^{(ℓ)}_n = w(𝖬𝖺𝗉^{(ℓ)}_n)`, in `[0, ∞]`. -/
noncomputable def partW (q : ℕ → ℝ≥0) (ℓ n : ℕ) : ℝ≥0∞ :=
  ∑' x : mapClasses ℓ n, (Quotient.out (x : Quotient BMap.isoSetoid)).weight q

/-- `W^{(ℓ)} = ∑_n W^{(ℓ)}_n`, with `W^{(0)} = 1` (the vertex map). -/
noncomputable def partWfull (q : ℕ → ℝ≥0) (ℓ : ℕ) : ℝ≥0∞ :=
  if ℓ = 0 then 1 else ∑' n, partW q ℓ n

/-- `W^{(ℓ)}_• = ∑_n n W^{(ℓ)}_n`, with `W^{(0)}_• = 1` (the vertex map). -/
noncomputable def partWpt (q : ℕ → ℝ≥0) (ℓ : ℕ) : ℝ≥0∞ :=
  if ℓ = 0 then 1 else ∑' n : ℕ, (n : ℝ≥0∞) * partW q ℓ n

/-- The finite maps of perimeter `2ℓ`, up to isomorphism. -/
def allMapClasses (ℓ : ℕ) : Set (Quotient BMap.isoSetoid) := ⋃ n, mapClasses ℓ n

/-- The law `ℙ^{(ℓ)}`: mass `w(m) / W^{(ℓ)}` at each finite map of perimeter `2ℓ`. -/
noncomputable def boltzmannLaw (q : ℕ → ℝ≥0) (ℓ : ℕ) : Measure BMap :=
  Measure.sum fun x : allMapClasses ℓ =>
    ((Quotient.out (x : Quotient BMap.isoSetoid)).weight q / partWfull q ℓ) •
      Measure.dirac (Quotient.out (x : Quotient BMap.isoSetoid))

/-- `ℙ^{(ℓ)}( · | |m| = N)`: mass `w(m) / W^{(ℓ)}_N` at each such map with `N` vertices. -/
noncomputable def boltzmannSized (q : ℕ → ℝ≥0) (ℓ N : ℕ) : Measure BMap :=
  Measure.sum fun x : mapClasses ℓ N =>
    ((Quotient.out (x : Quotient BMap.isoSetoid)).weight q / partW q ℓ N) •
      Measure.dirac (Quotient.out (x : Quotient BMap.isoSetoid))

/-- The law `ℙ^{(ℓ)}_•`: mass `w(m) / W^{(ℓ)}_•` at each `(m, v)`, `v` a vertex of `m`. -/
noncomputable def pointedBoltzmannLaw (q : ℕ → ℝ≥0) (ℓ : ℕ) : Measure PMap :=
  Measure.sum fun x : allMapClasses ℓ =>
    Measure.sum fun v : (Quotient.out (x : Quotient BMap.isoSetoid)).Vertex =>
      ((Quotient.out (x : Quotient BMap.isoSetoid)).weight q / partWpt q ℓ) •
        Measure.dirac ⟨Quotient.out (x : Quotient BMap.isoSetoid), v⟩

/-- `μ` is the law `ℙ^{(ℓ)}_∞`: the local limit of `ℙ^{(ℓ)}( · | |m| = N)` as `N → ∞`, ball value by
ball value. -/
def IsInfiniteBoltzmann (q : ℕ → ℝ≥0) (ℓ : ℕ) (μ : Measure BMap) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (r : ℕ) (m₀ : BMap),
    let S := {m : BMap | RootedMap.AgreeUpTo r m₀.toRootedMap m.toRootedMap}
    Tendsto (fun N => boltzmannSized q ℓ N S) atTop (𝓝 (μ S))

theorem IsWeightClass._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

theorem IsWeightClass._proof_2 : Nat.AtLeastTwo (2 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 2 (@Nat.instNeZeroSucc 1)

theorem IsWeightClass._proof_3 : Nat.AtLeastTwo (3 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 3 (@Nat.instNeZeroSucc 2)

attribute [local instance high] IsWeightClass._proof_1 IsWeightClass._proof_2
  IsWeightClass._proof_3

/-- The weight sequences of Section 6 (replacing "admissible, critical and non-generic"): `q_k ≠ 0` for some `k ≥ 1`,
`c, γ > 0`, `1/2 < θ < 3/2`, `q_k ∼ c γ^{k-1} k^{-θ-1}`, and `Z = 1/(4γ) > 1` with
`f_q(Z) = 1 - 1/Z`, `Z² f_q'(Z) = 1`, `f_q(z) = ∑_{k ≥ 1} binom(2k-1, k) q_k z^{k-1}` (in `[0, ∞]`). -/
def IsWeightClass (q : ℕ → ℝ≥0) (c γ θ : ℝ) : Prop :=
  (∃ k, 1 ≤ k ∧ q k ≠ 0) ∧ 0 < c ∧ 0 < γ ∧ 1 / 2 < θ ∧ θ < 3 / 2 ∧
  ((fun k : ℕ => (q k : ℝ)) ~[atTop] fun k => c * γ ^ (k - 1) * (k : ℝ) ^ (-θ - 1)) ∧
  1 < 1 / (4 * γ) ∧
  ∑' k : ℕ, ((Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) * (q (k + 1) : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * γ)) ^ k) = ENNReal.ofReal (1 - 4 * γ) ∧
  ∑' k : ℕ, ((Nat.choose (2 * k + 1) (k + 1) : ℝ≥0∞) * (q (k + 1) : ℝ≥0∞) * (k : ℝ≥0∞) *
      ENNReal.ofReal (1 / (4 * γ)) ^ (k + 1)) = 1

/-- `γ = 1/(4θ + 2)` in `eq:explicite`. -/
noncomputable def explicitGamma (θ : ℝ) : ℝ := 1 / (4 * θ + 2)

/-- `c = -√π / (2 Γ(1/2 - θ))` in `eq:explicite`. -/
noncomputable def explicitC (θ : ℝ) : ℝ := -√Real.pi / (2 * Real.Gamma (1 / 2 - θ))

/-- `eq:explicite`: `q_k = c γ^{k-1} Γ(k - θ - 1/2) / Γ(1/2 + k)` for `k ≥ 2`, and `0` for `k ≤ 1`. -/
noncomputable def explicitWeight (θ : ℝ) (k : ℕ) : ℝ≥0 :=
  if 2 ≤ k then
    Real.toNNReal (explicitC θ * explicitGamma θ ^ (k - 1) * Real.Gamma (k - θ - 1 / 2) /
      Real.Gamma (1 / 2 + k))
  else 0

/-- `h↘(ℓ) = 2^{-2ℓ} binom(2ℓ, ℓ)` (`eq:egalbullet`). -/
noncomputable def hDown (ℓ : ℕ) : ℝ := (Nat.choose (2 * ℓ) ℓ : ℝ) / 4 ^ ℓ

/-- `h↑(ℓ) = ∑_{j < ℓ} h↘(j)`, so that `h↑(0) = 0` and `h↘(ℓ) = h↑(ℓ+1) - h↑(ℓ)`. -/
noncomputable def hUp (ℓ : ℕ) : ℝ := ∑ j ∈ Finset.range ℓ, hDown j

/-- `f↑(ℓ) = h↑(ℓ) / (W^{(ℓ)} γ^ℓ)`. -/
noncomputable def fUp (q : ℕ → ℝ≥0) (γ : ℝ) (ℓ : ℕ) : ℝ := hUp ℓ / ((partWfull q ℓ).toReal * γ ^ ℓ)

/-- `f↘(ℓ) = h↘(ℓ) / (W^{(ℓ)} γ^ℓ)`. -/
noncomputable def fDown (q : ℕ → ℝ≥0) (γ : ℝ) (ℓ : ℕ) : ℝ :=
  hDown ℓ / ((partWfull q ℓ).toReal * γ ^ ℓ)

/-- `𝖼_q = π c / (Γ(1 + θ) cos((1 + θ) π))`. -/
noncomputable def cq (c θ : ℝ) : ℝ :=
  Real.pi * c / (Real.Gamma (1 + θ) * Real.cos ((1 + θ) * Real.pi))

section EdgePeeling

variable {m : RootedMap}

/-- The cycles that replace the cycle `d :: c` when `d` is peeled: if the face on the left of `d`
is explored (event `G_{k₁,k₂}`), the two nonempty arcs of `c` around `m.edge d`; otherwise (event
`C_k`), the other sides of that face followed by `c`. -/
noncomputable def peelHole (faces : Set m.Face) (d : m.Dart) (c : List m.Dart) :
    List (List m.Dart) :=
  if m.leftFace d ∈ faces then
    [c.takeWhile (· ≠ m.edge d), (c.dropWhile (· ≠ m.edge d)).drop 1].filter (· ≠ [])
  else
    [(List.range (Function.minimalPeriod m.face d - 1)).map
        (fun i => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - i)) d)) ++ c]

/-- The map with holes obtained by peeling the dart `d` of one of the cycles of `e`. -/
noncomputable def edgePeel (e : WithHoles m) (d : m.Dart) : WithHoles m where
  holes := e.holes.flatMap fun c => if d ∈ c then peelHole e.faces d (WithHoles.after d c) else [c]
  faces := insert (m.leftFace d) e.faces

/-- The maps with holes obtained from the root face by edge peeling. -/
inductive EdgeReachable : WithHoles m → Prop
  | start : EdgeReachable (WithHoles.start m)
  | peel (e : WithHoles m) (d : m.Dart) :
      EdgeReachable e → (∃ c ∈ e.holes, d ∈ c) → EdgeReachable (edgePeel e d)

/-- The internal vertices of `e`: every dart from them has an explored face on its left, and
neither it nor its reverse is on a cycle. -/
def internalVertexSet (e : WithHoles m) : Set m.Vertex :=
  {x | ∀ d, RootedMap.origin d = x →
    m.leftFace d ∈ e.faces ∧ ∀ c ∈ e.holes, d ∉ c ∧ m.edge d ∉ c}

/-- `|e|`, the number of internal vertices of `e`. -/
noncomputable def internalVertices (e : WithHoles m) : ℕ := (internalVertexSet e).ncard

/-- The vertices of the map filling the hole bounded by `c`. -/
def fillingVertices (c : List m.Dart) : Set m.Vertex :=
  {x | ∃ d, RootedMap.origin d = x ∧ (d ∈ c ∨ m.leftFace d ∈ m.inside c)}

end EdgePeeling

/-- A peeling algorithm: it chooses a dart of a cycle of each map with holes, or `none` (`†`),
depending only on the isomorphism class of the (reachable) map with holes. -/
structure EdgePeelingAlgorithm where
  /-- The dart to peel. -/
  next : (m : BMap) → WithHoles m.toRootedMap → Option m.Dart
  mem_hole : ∀ m e d, next m e = some d → ∃ c ∈ e.holes, d ∈ c
  next_eq : ∀ (m m' : BMap) (e : WithHoles m.toRootedMap) (e' : WithHoles m'.toRootedMap)
    (f : m.Dart → m'.Dart), EdgeReachable e → EdgeReachable e' → WithHoles.IsIso f e e' →
      next m' e' = (next m e).map (WithHoles.across f)

namespace EdgePeelingAlgorithm

variable (A : EdgePeelingAlgorithm)

/-- The branching edge-peeling exploration `𝔢_0(m) ⊂ 𝔢_1(m) ⊂ ⋯ ⊂ m`. -/
noncomputable def explore (m : BMap) : ℕ → WithHoles m.toRootedMap
  | 0 => WithHoles.start m.toRootedMap
  | n + 1 =>
    match A.next m (explore m n) with
    | some d => edgePeel (explore m n) d
    | none => explore m n

/-- The exploration never stops while a hole remains. -/
def IsExhaustive : Prop :=
  ∀ (m : BMap) (e : WithHoles m.toRootedMap), EdgeReachable e → e.holes ≠ [] → A.next m e ≠ none

/-- The filtration `(ℱ_n)`: the measurable events determined by `𝔢_0(m), …, 𝔢_n(m)`. -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace BMap) where
  seq n :=
    { MeasurableSet' := fun S => MeasurableSet S ∧ ∀ m m' : BMap,
        (∀ i ≤ n, (A.explore m i).Same (A.explore m' i)) → (m ∈ S ↔ m' ∈ S)
      measurableSet_empty := ⟨.empty, fun _ _ _ => Iff.rfl⟩
      measurableSet_compl := fun _ h => ⟨h.1.compl, fun m m' e => not_congr (h.2 m m' e)⟩
      measurableSet_iUnion := fun _ h => ⟨.iUnion fun i => (h i).1, fun m m' e =>
        mem_iUnion.trans ((exists_congr fun i => (h i).2 m m' e).trans mem_iUnion.symm)⟩ }
  mono' := fun _ _ hmn _ h => ⟨h.1, fun m m' e => h.2 m m' fun i hi => e i (hi.trans hmn)⟩
  le' := fun _ _ h => h.1

/-- The cycle martingale `∑_i f↑(ℓ_i(n))`, `ℓ_i(n)` the half-perimeters of the holes of `𝔢_n`. -/
noncomputable def cycleMart (q : ℕ → ℝ≥0) (γ : ℝ) (n : ℕ) (m : BMap) : ℝ :=
  ((A.explore m n).holes.map fun c => fUp q γ (c.length / 2)).sum

/-- The area martingale `|𝔢_n| + ∑_i f↘(ℓ_i(n))`. -/
noncomputable def areaMart (q : ℕ → ℝ≥0) (γ : ℝ) (n : ℕ) (m : BMap) : ℝ :=
  (internalVertices (A.explore m n) : ℝ) +
    ((A.explore m n).holes.map fun c => fDown q γ (c.length / 2)).sum

/-- One step `(n, 𝒞) ↦ (j + 1, pick(cycles replacing 𝒞))` of a distinguished cycle, `j ≥ n` the
first time a dart of `𝒞` is peeled; unchanged if there is none, `none` standing for `†`. -/
noncomputable def distStep (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart)) :
    ℕ × Option (List m.Dart) → ℕ × Option (List m.Dart)
  | (n, none) => (n, none)
  | (n, some c) =>
    if h : ∃ j, n ≤ j ∧ ∃ d ∈ c, A.next m (A.explore m j) = some d then
      match A.next m (A.explore m (Nat.find h)) with
      | some d =>
        (Nat.find h + 1, pick (peelHole (A.explore m (Nat.find h)).faces d (WithHoles.after d c)))
      | none => (n, none)
    else (n, some c)

/-- The distinguished cycles `𝒞(i)`, with the times from which they are watched. -/
noncomputable def distSeq (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart)) :
    ℕ → ℕ × Option (List m.Dart)
  | 0 => (0, some m.boundary)
  | i + 1 => A.distStep m pick (distSeq m pick i)

/-- The half-perimeter of `𝒞(i)`, `0` for `†`. -/
noncomputable def distHalfPerim (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart))
    (i : ℕ) : ℕ :=
  (((A.distSeq m pick i).2).map List.length).getD 0 / 2

/-- The rule for `𝒞_∞`: the new cycle whose hole is filled with an infinite map. -/
noncomputable def pickInfinite (m : RootedMap) (l : List (List m.Dart)) : Option (List m.Dart) :=
  l.find? fun c => (m.inside c).Infinite

/-- The rule for `𝒞_•`: the new cycle whose hole contains `v`. -/
noncomputable def pickPointed (m : RootedMap) (v : m.Vertex) (l : List (List m.Dart)) :
    Option (List m.Dart) :=
  l.find? fun c => v ∈ fillingVertices c

/-- The rule for `𝒞_*`: the new cycle of largest perimeter, the first one in case of a tie. -/
noncomputable def pickLargest {D : Type} (l : List (List D)) : Option (List D) :=
  l.find? fun c => ∀ c' ∈ l, c'.length ≤ c.length

/-- `P_∞(i)`, the half-perimeter of `𝒞_∞(i)`. -/
noncomputable def perimInf (m : BMap) (i : ℕ) : ℕ :=
  A.distHalfPerim m (pickInfinite m.toRootedMap) i

/-- `P_•(i)`, the half-perimeter of `𝒞_•(i)` for the pointed map `p = (m, v_•)`. -/
noncomputable def perimPointed (p : PMap) (i : ℕ) : ℕ :=
  A.distHalfPerim p.map (pickPointed p.map.toRootedMap p.pt) i

/-- `P_*(i)`, the half-perimeter of the locally largest cycle `𝒞_*(i)`. -/
noncomputable def perimLargest (m : BMap) (i : ℕ) : ℕ :=
  A.distHalfPerim m pickLargest i

end EdgePeelingAlgorithm

end DefsMaps

end GrowthFragmentationMartingales

/-! ## Convergence in distribution for `J₁` (restated from arXiv:1507.02265) -/

namespace PlanarMapsGrowthFragmentations

section DefsSkorokhod

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

-- Only a spelling: the Solution's instance `NormedSpace ℝ ℝ` of the integrals below.
attribute [local instance high] NormedField.toNormedSpace

/-- `J₁` convergence on `[0, ∞)`: increasing bijections `c n → id` uniformly with `f n ∘ c n → g`
uniformly on every `[0, T]`. -/
def J1Tendsto {E : Type*} [PseudoMetricSpace E] (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) : Prop :=
  ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
    ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T)

/-- `Φ` is continuous on `D(ℝ₊, E) × M`, with `J₁` on the first factor, at càdlàg paths. -/
def J1Continuous {E M : Type*} [PseudoMetricSpace E] [TopologicalSpace M]
    (Φ : (ℝ≥0 → E) × M → ℝ) : Prop :=
  ∀ (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) (x : ℕ → M) (y : M), (∀ n, IsCadlag (f n)) → IsCadlag g →
    J1Tendsto f g → Tendsto x atTop (𝓝 y) → Tendsto (fun n => Φ (f n, x n)) atTop (𝓝 (Φ (g, y)))

section Law

variable {E M ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace M]
  [MeasurableSpace M] {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*}
  [MeasurableSpace Ω']

/-- Joint convergence in distribution, for `J₁`, of a.e. measurable, a.s. càdlàg random paths and
random elements of `M`: `E[Φ(Y n, S n)] → E[Φ(Z, R)]` for bounded measurable `J₁`-continuous `Φ`. -/
def TendstoInLawJoint (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → E)
    (S : ∀ n, Ω n → M) (ν : Measure Ω') (Z : Ω' → ℝ≥0 → E) (R : Ω' → M) : Prop :=
  (∀ n, (∀ t, AEMeasurable (fun ω => Y n ω t) (μ n)) ∧ AEMeasurable (S n) (μ n)) ∧
    ((∀ t, AEMeasurable (fun ω => Z ω t) ν) ∧ AEMeasurable R ν) ∧
    (∀ n, ∀ᵐ ω ∂μ n, IsCadlag (Y n ω)) ∧ (∀ᵐ ω ∂ν, IsCadlag (Z ω)) ∧
    ∀ Φ : (ℝ≥0 → E) × M → ℝ, Measurable Φ → (∃ C, ∀ z, |Φ z| ≤ C) → J1Continuous Φ →
      Tendsto (fun n => ∫ ω, Φ (Y n ω, S n ω) ∂μ n) l (𝓝 (∫ ω, Φ (Z ω, R ω) ∂ν))

/-- Convergence in distribution of random càdlàg paths with values in `E`, for `J₁`. -/
def TendstoInLaw (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ≥0 → E)
    (ν : Measure Ω') (Z : Ω' → ℝ≥0 → E) : Prop :=
  TendstoInLawJoint l μ Y (fun _ _ => ()) ν Z fun _ => ()

end Law

end DefsSkorokhod

end PlanarMapsGrowthFragmentations

/-! ## The statements -/

namespace GrowthFragmentationMartingales

section Statements

open MeasureTheory ProbabilityTheory Filter Set Topology Asymptotics
open PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

theorem IsKappaThetaCell._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

theorem c0Const._proof_1 : Nat.AtLeastTwo (2 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 2 (@Nat.instNeZeroSucc 1)

attribute [local instance high] IsKappaThetaCell._proof_1 c0Const._proof_1

/-- `cL` is the characteristics of the Eve cell of the growth-fragmentation with cumulant `κ_θ`, in
locally largest form: unkilled, Lévy measure carried by `[-log 2, ∞)`, `κ = κ_θ` on `(θ, 2θ + 1)`. -/
def IsKappaThetaCell (θ : ℝ) (cL : Characteristics) : Prop :=
  cL.killing = 0 ∧ cL.levy (Iio (-Real.log 2)) = 0 ∧
    ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)

/-- For the weight sequences of the class, `0 < W^{(ℓ)} < ∞`, `W^{(ℓ)}_• < ∞`, and `ℙ^{(ℓ)}`,
`ℙ^{(ℓ)}_•` are probability measures (`ℓ ≥ 1`). -/
def WeightClassNondegenerate : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → ∀ ℓ : ℕ, 1 ≤ ℓ →
    0 < partWfull q ℓ ∧ partWfull q ℓ < ⊤ ∧ partWpt q ℓ < ⊤ ∧
      IsProbabilityMeasure (boltzmannLaw q ℓ) ∧ IsProbabilityMeasure (pointedBoltzmannLaw q ℓ)

/-- The weight sequence `eq:explicite` belongs to the class for every `1/2 < θ < 3/2`. -/
def ExplicitWeightInClass : Prop :=
  ∀ θ ∈ Ioo (1 / 2 : ℝ) (3 / 2), IsWeightClass (explicitWeight θ) (explicitC θ) (explicitGamma θ) θ

/-- The infinite Boltzmann map `ℙ^{(ℓ)}_∞` exists. -/
def ExistsInfiniteBoltzmann : Prop :=
  ∀ (q : ℕ → ℝ≥0) (c γ θ : ℝ), IsWeightClass q c γ θ → ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ μ : Measure BMap, IsInfiniteBoltzmann q ℓ μ

/-- There is a peeling algorithm that never stops while a hole remains. -/
def ExistsExhaustiveAlgorithm : Prop := ∃ A : EdgePeelingAlgorithm, A.IsExhaustive

/-- The characteristics of the growth-fragmentation with cumulant `κ_θ`, in locally largest form,
exist for every `1/2 < θ ≤ 3/2` (a consequence of Proposition 5.2(iv)). -/
def ExistsKappaThetaCell : Prop :=
  ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∃ cL : Characteristics, IsKappaThetaCell θ cL

/-- **Proposition 6.4** (`prop:martingales`). Under `ℙ^{(ℓ)}`, `ℓ ≥ 1`, for every peeling
algorithm, the cycle martingale `f↑(𝓵(n))` and the area martingale `|𝔢_n| + f↘(𝓵(n))` are
nonnegative `(ℱ_n)`-martingales, `|m|` is integrable and the area martingale is `E[|m| | ℱ_n]`. If
the algorithm never stops while a hole remains (an added hypothesis: the conclusion fails for the
algorithm that stops at once), the cycle martingale tends to `0` a.s. and is not uniformly
integrable. -/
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

/-- **Proposition 6.6** (`prop:scalingll`). For an exhaustive peeling algorithm, with
`𝖼_q = π c / (Γ(1 + θ) cos((1 + θ) π))`, in distribution for `J₁` as `ℓ → ∞`:
`(ℓ^{-1} P_∞(⌊ℓ^θ t⌋))_t → (Y⁺_θ(𝖼_q t))_t` under `ℙ^{(ℓ)}_∞`,
`(ℓ^{-1} P_*(⌊ℓ^θ t⌋))_t → (X_θ(𝖼_q t))_t` under `ℙ^{(ℓ)}`, and
`(ℓ^{-1} P_•(⌊ℓ^θ t⌋))_t → (Y⁻_θ(𝖼_q t))_t` under `ℙ^{(ℓ)}_•`; the first holds for every choice of
laws `ℙ^{(ℓ)}_∞` satisfying `IsInfiniteBoltzmann`; the limits are the cell processes
from `1` of index `-θ` with characteristics `cp`, `cL`, `cm`. Ties in `𝒞_*` go to the first new
cycle; `†` has half-perimeter `0`. -/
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

end Statements

/-! ## The compared theorems -/

/-- Companion statement: cell systems, hence drivers, exist for every characteristics. -/
theorem existsCellDriving : ExistsCellDriving := by
  sorry

/-- Companion statement: the shifted characteristics exist. -/
theorem existsShift : ExistsShift := by
  sorry

/-- Companion statement: characteristics with cumulant `κ_θ` exist. -/
theorem existsKappaThetaCell : ExistsKappaThetaCell := by
  sorry

/-- Companion statement: the partition functions are finite, the laws probability measures. -/
theorem weightClassNondegenerate : WeightClassNondegenerate := by
  sorry

/-- Companion statement: the weight sequence `eq:explicite` belongs to the class. -/
theorem explicitWeightInClass : ExplicitWeightInClass := by
  sorry

/-- Companion statement: the infinite Boltzmann maps exist. -/
theorem existsInfiniteBoltzmann : ExistsInfiniteBoltzmann := by
  sorry

/-- Companion statement: exhaustive peeling algorithms exist. -/
theorem existsExhaustiveAlgorithm : ExistsExhaustiveAlgorithm := by
  sorry

/-- **Proposition 6.4** (`prop:martingales`): the cycle and area martingales of edge peeling. -/
theorem proposition6_4 : Proposition6_4 := by
  sorry

/-- **Proposition 6.6** (`prop:scalingll`): the scaling limits of the perimeters. -/
theorem proposition6_6 : Proposition6_6 := by
  sorry

end GrowthFragmentationMartingales
