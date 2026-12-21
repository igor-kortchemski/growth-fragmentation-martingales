/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.TriangleStopped
public import GrowthFragmentationMartingales.Proofs.C67.EndpointCell
public import PlanarMapsGrowthFragmentations.StageB.StatefulPeelingTranscript
public import PlanarMapsGrowthFragmentations.Proofs.Lemma13PerimeterLaw
public import PlanarMapsGrowthFragmentations.Results.LayersExist
public import PlanarMapsGrowthFragmentations.Results.LocallyLargestChain

@[expose] public section

open PlanarMapsGrowthFragmentations WithHoles PeelingD2 StatefulPeeling
open MeasureTheory Set Filter Counting
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.C67

/-- Fill out a finite replay with an exhaustive choice on all remaining
states. At a live replayed contour the original choice has priority. -/
private noncomputable def completeTriangleAlgorithm (A : PeelingAlgorithm) : PeelingAlgorithm where
  next T h := (A.next T h).or h.holes.flatten.head?
  mem_hole := by
    intro T h d hd
    cases hn : A.next T h with
    | none =>
      change (A.next T h).or _ = some d at hd
      rw [hn] at hd
      exact List.mem_flatten.mp (List.mem_of_head? hd)
    | some a =>
      change (A.next T h).or _ = some d at hd
      rw [hn] at hd
      exact Option.some.inj hd ▸ A.mem_hole T h a hn
  next_eq := by
    intro T U h j f hh hj hf
    rw [A.next_eq T U h j f hh hj hf]
    cases A.next T h with
    | some a => rfl
    | none =>
      change j.holes.flatten.head? = h.holes.flatten.head?.map (across f)
      rw [hf.holes, ← List.map_flatten, List.head?_map]

private theorem completeTriangleAlgorithm_exhaustive (A : PeelingAlgorithm)
    (T : Triangulation) (n : ℕ)
    (h : (completeTriangleAlgorithm A).next T ((completeTriangleAlgorithm A).explore T n) = none) :
    ((completeTriangleAlgorithm A).explore T n).holes = [] := by
  let e := (completeTriangleAlgorithm A).explore T n
  change (A.next T e).or _ = none at h
  have hh : e.holes.flatten = [] := by
    cases hA : A.next T e with
    | none =>
      rw [hA] at h
      exact List.head?_eq_none_iff.mp h
    | some d => rw [hA] at h; contradiction
  by_contra hn
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hn
  exact (valid_of_reachable (explore_reachable _ T n)).nonempty c hc
    (List.flatten_eq_nil_iff.mp hh c hc)

private theorem triangleActive_none_succ (T : Triangulation) (n : ℕ)
    (h : triangleActive T n = none) : triangleActive T (n + 1) = none := by
  have h₀ := (triangleActive_none_iff T n).mp h
  have hs : triangleLargestPolicy.run T (n + 1) = triangleLargestPolicy.run T n := by
    rw [Policy.run]
    dsimp only
    rw [h₀]
    rfl
  exact (triangleActive_none_iff T (n + 1)).mpr (hs.symm ▸ h₀)

/-- For each fixed horizon, the states of the stopped policy along its
continuing contour are the root left-twig of an exhaustive algorithm. -/
theorem triangle_policy_root_twig (N : ℕ) :
    ∃ A : PeelingAlgorithm,
      (∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = []) ∧
      (∀ T j, j ≤ N →
        A.twigFrom T (0, T.boundary) j = (triangleActive T j).map (fun c => (j, c))) ∧
      ∀ T j, j < N → ∀ c, triangleActive T j = some c →
        ∃ d ∈ c, triangleLargestPolicy.selected (triangleLargestPolicy.run T j).1
          (triangleLargestPolicy.run T j).2 = some (c, d) ∧
          A.children T (j, c) = (Twigs.newCycles d c).map (fun b => (j + 1, b)) := by
  obtain ⟨B, hrun, hnext⟩ := StageB.LemmaE2.exists_algorithm_replay triangleLargestPolicy N
  let A := completeTriangleAlgorithm B
  have hAgree (T : Triangulation) (j : ℕ) (hj : j ≤ N)
      (hl : triangleActive T j ≠ none) : A.explore T j = (triangleLargestPolicy.run T j).1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hprev : triangleActive T j ≠ none := fun h =>
        hl (triangleActive_none_succ T j h)
      have hr := ih (by omega) hprev
      cases hc : triangleActive T j with
      | none => exact (hprev hc).elim
      | some c =>
        obtain ⟨d, _, hs, _⟩ := triangleActive_step hc
        have hB := hnext T j (by omega)
        rw [hrun T j (by omega), hs] at hB
        have hn : A.next T (A.explore T j) = some d := by
          change (B.next T (A.explore T j)).or _ = some d
          rw [hr, hB]
          rfl
        rw [Twigs.explore_succ_some hn, hr, triangleLargestPolicy.run_succ_of_selected hs]
  have hchild (T : Triangulation) (j : ℕ) (hj : j < N) (c : List T.Dart)
      (hc : triangleActive T j = some c) :
      ∃ d ∈ c, triangleLargestPolicy.selected (triangleLargestPolicy.run T j).1
        (triangleLargestPolicy.run T j).2 = some (c, d) ∧
        A.children T (j, c) = (Twigs.newCycles d c).map (fun b => (j + 1, b)) ∧
        triangleActive T (j + 1) = (Twigs.newCycles d c).head? := by
    obtain ⟨d, hd, hs, hnew⟩ := triangleActive_step hc
    have hr := hAgree T j hj.le (hc ▸ by simp)
    have hB := hnext T j hj
    rw [hrun T j hj.le, hs] at hB
    have hn : A.next T (A.explore T j) = some d := by
      change (B.next T (A.explore T j)).or _ = some d
      rw [hr, hB]
      rfl
    exact ⟨d, hd, hs, Twigs.children_of_peel (Twigs.aliveAt_self A (j, c)) hd hn, hnew⟩
  refine ⟨A, completeTriangleAlgorithm_exhaustive B, ?_, ?_⟩
  · intro T j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Twigs.twigFrom_succ, ih (by omega)]
      cases hc : triangleActive T j with
      | none =>
        rw [triangleActive_none_succ T j hc]
        rfl
      | some c =>
        obtain ⟨d, _, _, hdc, hnew⟩ := hchild T j (by omega) c hc
        rw [hnew]
        change (A.children T (j, c))[0]? = _
        rw [hdc, List.getElem?_map, ← List.head?_eq_getElem?]
  · intro T j hj c hc
    obtain ⟨d, hd, hs, ht, _⟩ := hchild T j hj c hc
    exact ⟨d, hd, hs, ht⟩

/-- The active boundary perimeter, with zero at the end of the exploration. -/
noncomputable def trianglePerimeter (T : Triangulation) (j : ℕ) : ℕ :=
  ((triangleActive T j).map List.length).getD 0

/-- Perimeter of the frozen daughter at a step, with zero if the peel made no daughter. -/
noncomputable def triangleDaughter (T : Triangulation) (j : ℕ) : ℕ :=
  (((triangleLargestPolicy.selected (triangleLargestPolicy.run T j).1
      (triangleLargestPolicy.run T j).2).bind fun (c, d) =>
    (Twigs.newCycles d c)[1]?).map List.length).getD 0

theorem triangle_policy_root_marks (N : ℕ) :
    ∃ A : PeelingAlgorithm,
      (∀ T n, A.next T (A.explore T n) = none → (A.explore T n).holes = []) ∧
      (∀ T i, i ≤ N → (A.cycle T [] i).length = trianglePerimeter T i) ∧
      (∀ T i, i < N → A.daughterSize T [] i = triangleDaughter T i) := by
  obtain ⟨A, hex, ht, hc⟩ := triangle_policy_root_twig N
  refine ⟨A, hex, ?_, ?_⟩
  · intro T i hi
    simp only [PeelingAlgorithm.cycle, PeelingAlgorithm.twigStart, Option.bind_some, ht _ _ hi,
      trianglePerimeter]
    cases triangleActive T i <;> rfl
  · intro T i hi
    simp only [PeelingAlgorithm.daughterSize, PeelingAlgorithm.twigStart, Option.bind_some,
      PeelingAlgorithm.daughterAt, ht _ _ hi.le, triangleDaughter]
    cases ha : triangleActive T i with
    | none => rw [(triangleActive_none_iff T i).mp ha]; rfl
    | some c =>
      obtain ⟨d, _, hs, hd⟩ := hc T i hi c ha
      simp only [Option.map_some, Option.bind_some, hs, hd, List.getElem?_map]
      cases (Twigs.newCycles d c)[1]? <;> rfl

private theorem trianglePerimeter_iso {T U : Triangulation} (h : T.Iso U) (j : ℕ) :
    trianglePerimeter T j = trianglePerimeter U j := by
  obtain ⟨e⟩ := iso_mapIso h
  have he := triangleLargestPolicy.run_iso e j
  have hp := same_perimeters ⟨_, he.1⟩
  unfold trianglePerimeter triangleActive
  cases hs : (triangleLargestPolicy.run T j).2 with
  | none => simp [hs, ← he.2]
  | some i =>
    simp only [hs, ← he.2, Option.bind_some]
    rw [← List.getElem?_map, ← List.getElem?_map, hp]

private theorem triangleDaughter_iso {T U : Triangulation} (h : T.Iso U) (j : ℕ) :
    triangleDaughter T j = triangleDaughter U j := by
  obtain ⟨e⟩ := iso_mapIso h
  have he := triangleLargestPolicy.run_iso e j
  unfold triangleDaughter
  rw [← he.2, triangleLargestPolicy.selected_iso he.1, Proposition3Finite.across_darts]
  cases triangleLargestPolicy.selected (triangleLargestPolicy.run T j).1
    (triangleLargestPolicy.run T j).2 with
  | none => rfl
  | some x =>
    obtain ⟨c, d⟩ := x
    have hc : (Twigs.newCycles d c).map (List.map e.darts) =
        Twigs.newCycles (e.darts d) (c.map e.darts) := by
      unfold Twigs.newCycles
      rw [List.map_mergeSort, RootStep.map_peelHole, Proposition3Finite.map_after]
      intro a _ b _
      simp
    simp only [Option.map_some, Option.bind_some, ← hc, List.getElem?_map]
    cases (Twigs.newCycles d c)[1]? <;> simp

/-- Restrict an observable to the finite maps of the specified perimeter. -/
noncomputable def finiteTriangleObservation {β : Type*} [Inhabited β]
    (p : ℕ) (f : Triangulation → β) (T : Triangulation) : β :=
  if Finite T.Dart ∧ T.perimeter = p then f T else default

theorem measurable_finiteTriangleObservation {β : Type*} [Inhabited β] [Countable β]
    [MeasurableSpace β] (p : ℕ) (f : Triangulation → β)
    (hf : ∀ ⦃V W : Triangulation⦄, V.Iso W → f V = f W) :
    Measurable (finiteTriangleObservation p f) := by
  have hm (k : β) : MeasurableSet {T : Triangulation |
      Finite T.Dart ∧ T.perimeter = p ∧ f T = k} :=
    Proposition3Finite.measurable_finite_event p {T | f T = k}
      (fun {_ _} h hV => (hf h).symm.trans hV)
  refine measurable_to_countable' fun k => ?_
  by_cases hk : k = default
  · have hset : (finiteTriangleObservation p f) ⁻¹' {k} =
        {T | Finite T.Dart ∧ T.perimeter = p ∧ f T = k} ∪
          {T : Triangulation | Finite T.Dart ∧ T.perimeter = p}ᶜ := by
      ext T
      by_cases h : Finite T.Dart ∧ T.perimeter = p <;>
        simp [finiteTriangleObservation, h, ← and_assoc, hk]
    exact hset ▸ (hm k).union (BoltzmannProbability.measurableSet_finite_perimeter p).compl
  · have hset : (finiteTriangleObservation p f) ⁻¹' {k} =
        {T | Finite T.Dart ∧ T.perimeter = p ∧ f T = k} := by
      ext T
      by_cases h : Finite T.Dart ∧ T.perimeter = p <;>
        simp [finiteTriangleObservation, h, ← and_assoc, Ne.symm hk]
    exact hset ▸ hm k

/-- A measurable version of the active perimeter on the Boltzmann support. -/
noncomputable def trianglePerimeterObservation (p : ℕ) (T : Triangulation) (j : ℕ) : ℕ :=
  finiteTriangleObservation p (fun U => trianglePerimeter U j) T

/-- A measurable version of the frozen daughter perimeter on the Boltzmann support. -/
noncomputable def triangleDaughterObservation (p : ℕ) (T : Triangulation) (j : ℕ) : ℕ :=
  finiteTriangleObservation p (fun U => triangleDaughter U j) T

theorem measurable_trianglePerimeterObservation (p j : ℕ) :
    Measurable fun T => trianglePerimeterObservation p T j :=
  measurable_finiteTriangleObservation p _ (fun {_ _} h => trianglePerimeter_iso h j)

theorem measurable_triangleDaughterObservation (p j : ℕ) :
    Measurable fun T => triangleDaughterObservation p T j :=
  measurable_finiteTriangleObservation p _ (fun {_ _} h => triangleDaughter_iso h j)

theorem triangle_policy_marked_cylinder {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (x y : ℕ → ℕ) (hx : x 0 = p) :
    boltzmann p {T | (∀ i ≤ n, trianglePerimeterObservation p T i = x i) ∧
        ∀ i < n, triangleDaughterObservation p T i = y i} =
      ENNReal.ofReal (∏ i ∈ Finset.range n, markedKernel (x i) (x (i + 1), y i)) := by
  obtain ⟨A, hstop, hL, hD⟩ := triangle_policy_root_marks n
  refine (measure_congr ?_).trans (locallyLargestChain A hstop p hp n x y hx)
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  apply propext
  simp only [trianglePerimeterObservation, triangleDaughterObservation, finiteTriangleObservation,
    ite_eq_left hT]
  exact ⟨fun h => ⟨fun i hi => (hL T i hi).trans (h.1 i hi),
      fun i hi => (hD T i hi).trans (h.2 i hi)⟩,
    fun h => ⟨fun i hi => (hL T i hi).symm.trans (h.1 i hi),
      fun i hi => (hD T i hi).symm.trans (h.2 i hi)⟩⟩

private theorem measure_perimeter_prefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L D : Ω → ℕ → ℕ) (hL : ∀ i, Measurable fun T => L T i)
    (hD : ∀ i, Measurable fun T => D T i) (n : ℕ) (x : ℕ → ℕ) :
    μ {T | ∀ i ≤ n, L T i = x i} =
      ∑' y : Fin n → ℕ, μ {T | (∀ i ≤ n, L T i = x i) ∧ ∀ i : Fin n, D T i = y i} := by
  let E (y : Fin n → ℕ) : Set Ω := {T | (∀ i ≤ n, L T i = x i) ∧ ∀ i : Fin n, D T i = y i}
  have hu : {T | ∀ i ≤ n, L T i = x i} = ⋃ y : Fin n → ℕ, E y := by
    ext T
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨fun i => D T i, h, fun _ => rfl⟩, fun ⟨_, hy, _⟩ => hy⟩
  rw [hu]
  apply measure_iUnion
  · intro y z hyz
    exact Set.disjoint_left.mpr fun _ hy hz =>
      hyz (funext fun i => (hy.2 i).symm.trans (hz.2 i))
  · intro y
    have he : E y =
        (⋂ i : Fin (n + 1), {T | L T i = x i}) ∩ ⋂ i : Fin n, {T | D T i = y i} := by
      ext T
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact and_congr_left fun _ =>
        ⟨fun h i => h i (by have := i.isLt; omega), fun h i hi => h ⟨i, by omega⟩⟩
    rw [he]
    exact (MeasurableSet.iInter fun i : Fin (n + 1) => measurableSet_eq_fun (hL i) measurable_const).inter
      (MeasurableSet.iInter fun i : Fin n => measurableSet_eq_fun (hD i) measurable_const)

/-- The stopped locally largest triangulation exploration has the perimeter transition
law of Proposition 9. -/
theorem isLargestCycleChain_trianglePolicy {p : ℕ} (hp : 1 ≤ p) :
    IsLargestCycleChain (boltzmann p) p (trianglePerimeterObservation p) := by
  obtain ⟨B, hB⟩ := layersExist 0
  have hb : B.IsLayers := hB
  refine ⟨measurable_trianglePerimeterObservation p, fun n x hx => ?_⟩
  refine Eq.trans ?_ ((Lemma13Geometry.isLargestCycleChain_root hb hp).2 n x hx)
  rw [measure_perimeter_prefix (boltzmann p) (trianglePerimeterObservation p)
    (triangleDaughterObservation p) (measurable_trianglePerimeterObservation p)
    (measurable_triangleDaughterObservation p)]
  rw [measure_perimeter_prefix (boltzmann p) (fun T i => (B.cycle T [] i).length)
    (fun T i => B.daughterSize T [] i) (fun i => (Lemma13Geometry.measurable_rootState hb i).fst)
    (Lemma13Geometry.measurable_daughterSize hb)]
  congr 1
  funext y
  let z (i : ℕ) : ℕ := if hi : i < n then y ⟨i, hi⟩ else 0
  have he (f : Triangulation → ℕ → ℕ) :
      {T | ∀ i : Fin n, f T i = y i} = {T | ∀ i < n, f T i = z i} := by
    ext T
    exact ⟨fun h i hi => by simpa [z, hi] using h ⟨i, hi⟩,
      fun h i => by simpa [z, i.isLt] using h i i.isLt⟩
  have he' (L D : Triangulation → ℕ → ℕ) :
      {T | (∀ i ≤ n, L T i = x i) ∧ ∀ i : Fin n, D T i = y i} =
        {T | (∀ i ≤ n, L T i = x i) ∧ ∀ i < n, D T i = z i} := by
    exact congrArg (fun S : Set Triangulation => {T | ∀ i ≤ n, L T i = x i} ∩ S) (he D)
  rw [he', he', triangle_policy_marked_cylinder hp n x z hx,
    locallyLargestChain B (fun T _ hn => IsLayers.holes_of_next_none hb hn) p hp n x z hx]

/-- The rescaled path of the stopped triangulation exploration. -/
noncomputable def stoppedTrianglePerimeter (p : ℕ) (T : Triangulation) : Path :=
  fun t => (trianglePerimeter T ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) / p

private noncomputable def observedTrianglePath (p : ℕ) (T : Triangulation) : Path :=
  fun t => (trianglePerimeterObservation p T ⌊(p : ℝ) ^ (3 / 2 : ℝ) * t⌋₊ : ℝ) / p

private theorem aePath_observedTrianglePath (p : ℕ) :
    AEPath (boltzmann p) (observedTrianglePath p) := by
  refine ⟨fun t => ?_, ae_of_all _ fun T => ?_⟩
  · exact ((measurable_of_countable (fun k : ℕ => (k : ℝ) / p)).comp
      (measurable_trianglePerimeterObservation p _)).aemeasurable
  · exact SelfSimilarMarkovChains.isCadlag_floor_mul ((p : ℝ) ^ (3 / 2 : ℝ))
      (fun j => (trianglePerimeterObservation p T j : ℝ) / p)

/-- The absorbing chain supplies Proposition 9's otherwise unused index zero. -/
private theorem triangle_zero_chain {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsLargestCycleChain μ 0 (fun _ _ => 0) := by
  refine ⟨fun _ => measurable_const, fun n x hx => ?_⟩
  have hk (q : ℕ) : kernel 0 q = if q = 0 then 1 else 0 := by
    by_cases hq : q = 0
    · subst q
      norm_num [kernel, markedKernel]
    · simp [kernel, markedKernel, hq, Prod.ext_iff]
  by_cases hx' : ∀ i ≤ n, x i = 0
  · have hprod : ∏ i ∈ Finset.range n, kernel (x i) (x (i + 1)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hh := Finset.mem_range.mp hi
      simp [hx' i hh.le, hx' (i + 1) (by omega), hk]
    have hu : {ω : Ω | ∀ i ≤ n, 0 = x i} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact fun i hi => (hx' i hi).symm
    rw [hu, hprod, measure_univ, ENNReal.ofReal_one]
  · have he : ∃ i : ℕ, i ≤ n ∧ x i ≠ 0 := by push Not at hx'; exact hx'
    let j := Nat.find he
    have hj : j ≤ n ∧ x j ≠ 0 := Nat.find_spec he
    have hjpos : 0 < j := by by_contra! h; exact hj.2 (by simpa [show j = 0 by omega] using hx)
    have hprev : x (j - 1) = 0 := by
      by_contra h
      exact Nat.find_min he (show j - 1 < j by omega) ⟨by omega, h⟩
    have hh : kernel (x (j - 1)) (x ((j - 1) + 1)) = 0 := by
      simp [hprev, show j - 1 + 1 = j by omega, hk, hj.2]
    have ht : {ω : Ω | ∀ i ≤ n, 0 = x i} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hj.2 (h j hj.1).symm
    have hprod : ∏ i ∈ Finset.range n, kernel (x i) (x (i + 1)) = 0 :=
      Finset.prod_eq_zero (f := fun i => kernel (x i) (x (i + 1)))
        (Finset.mem_range.mpr (by omega : j - 1 < n)) hh
    rw [ht, measure_empty, hprod, ENNReal.ofReal_zero]

/-- Proposition 9 applies to the actual stopped exploration used for the volume comparison. -/
theorem tendstoInLaw_stoppedTrianglePerimeter_bck
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ≥0 → ℝ} (hξ : IsXi ξ μ) :
    TendstoInLaw atTop boltzmann stoppedTrianglePerimeter μ
      (fun w t => cellXTilde (ξ w) (2 * tTri * t)) := by
  have hnon : Nonempty Triangulation := by
    let := boltzmannProbability 1 (by omega)
    by_contra! h
    have he : (univ : Set Triangulation) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun T _ => (h.false T).elim)
    have hh := measure_univ (μ := boltzmann 1)
    rw [he, measure_empty] at hh
    exact zero_ne_one hh
  let T₀ := Classical.choice hnon
  let P (p : ℕ) : Measure Triangulation := if p = 0 then Measure.dirac T₀ else boltzmann p
  let L (p : ℕ) (T : Triangulation) (i : ℕ) : ℕ :=
    if p = 0 then 0 else trianglePerimeterObservation p T i
  let (p : ℕ) : IsProbabilityMeasure (P p) := by
    by_cases hp : p = 0
    · change IsProbabilityMeasure (if p = 0 then Measure.dirac T₀ else boltzmann p)
      rw [ite_eq_left hp]
      infer_instance
    · simpa [P, hp] using boltzmannProbability p (by omega)
  have hc (p : ℕ) : IsLargestCycleChain (P p) p (L p) := by
    by_cases hp : p = 0
    · subst p
      simpa only [L, ite_true] using triangle_zero_chain (P 0)
    · simpa only [P, L, hp, ite_false] using isLargestCycleChain_trianglePolicy
        (show 1 ≤ p by omega)
  have h := proposition9 (fun _ => Triangulation) P L hc Ω μ ξ hξ
  have ho : TendstoInLaw atTop boltzmann observedTrianglePath μ
      (fun w t => cellXTilde (ξ w) (2 * tTri * t)) := by
    apply tendstoInLawJoint_of_nat_add aePath_observedTrianglePath
      (fun _ => aemeasurable_const) 1
    unfold observedTrianglePath
    simpa only [P, L, Nat.succ_ne_zero, ite_false, Function.comp_apply] using
      h.comp_tendsto (tendsto_add_atTop_nat 1)
  apply Theorem1Node.TendstoInLaw.congr_ae ho _ (Eventually.of_forall fun _ => rfl)
  intro p
  filter_upwards [BoltzmannProbability.ae_finite_perimeter p] with T hT
  funext t
  simp [observedTrianglePath, stoppedTrianglePerimeter, trianglePerimeterObservation,
    finiteTriangleObservation, hT]

/-- The stopped perimeter has the canonical endpoint cell limit at the triangulation speed. -/
theorem tendstoInLaw_stoppedTrianglePerimeter {cL : Characteristics}
    (hL : IsKappaThetaCell (3 / 2) cL)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ) :
    TendstoInLaw atTop boltzmann stoppedTrianglePerimeter μ
      (fun w t => cellProcess (-(3 / 2)) 1 (ξ w) (ζ w)
        ((1 / KappaTheta.densityConstant (3 / 2)).toNNReal * (2 * tTri * t))) := by
  let := hξ.isProbabilityMeasure
  let a := (1 / KappaTheta.densityConstant (3 / 2)).toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr <| one_div_pos.mpr <|
    KappaTheta.densityConstant_pos (by norm_num)
  apply Theorem1Node.TendstoInLaw.congr_ae
    (tendstoInLaw_stoppedTrianglePerimeter_bck (isXi_endpoint_driver hL hξ))
  · exact fun _ => Eventually.of_forall fun _ => rfl
  · filter_upwards [DriverLLN.ae_lifetime_eq_top cL ξ ζ μ hξ hL.1] with w hw
    funext t
    rw [cellXTilde]
    change SelfSimilarMarkovChains.lamperti (3 / 2) (fun u => ξ w (a * u))
      (2 * tTri * t) = _
    rw [D61.lamperti_accelerate ha (hξ.cadlag w)]
    change SelfSimilarMarkovChains.lamperti (3 / 2) (ξ w) (a * (2 * tTri * t)) = _
    rw [P66.lamperti_eq_cellProcess_top, hw]

end GrowthFragmentationMartingales.C67
