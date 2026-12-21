/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteEquiv

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- Embedding a size stratum into all finite classes of its perimeter. -/
def sizedToAll (ℓ N : ℕ) (x : mapClasses ℓ N) : allMapClasses ℓ :=
  ⟨x.val, Set.mem_iUnion.mpr ⟨N, x.property⟩⟩

theorem sizedToAll_injective (ℓ N : ℕ) : Injective (sizedToAll ℓ N) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : allMapClasses ℓ => x.val) h)

theorem boltzmannSized_apply_finiteIsoInvariant (q : ℕ → ℝ≥0) (ℓ N : ℕ) {S : Set BMap}
    (hS : FiniteIsoInvariant S) :
    boltzmannSized q ℓ N S =
      (∑' x : {x : mapClasses ℓ N // Quotient.out x.val ∈ S},
        (Quotient.out x.val.val).weight q) / partW q ℓ N := by
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let : Countable (mapClasses ℓ N) := (sizedToAll_injective ℓ N).countable
  rw [boltzmannSized, Measure.sum_apply_of_countable, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  let T : Set (mapClasses ℓ N) := {x | Quotient.out x.val ∈ S}
  let w (x : mapClasses ℓ N) := (Quotient.out x.val).weight q * (partW q ℓ N)⁻¹
  calc
    _ = ∑' x : mapClasses ℓ N, T.indicator w x := by
      apply tsum_congr
      intro x
      let : Finite (Quotient.out x.val).Dart := (P61.mapClass_out_constraints x).1
      rw [Measure.smul_apply, dirac_finiteIsoInvariant hS _, smul_eq_mul, div_eq_mul_inv]
      by_cases hx : Quotient.out x.val ∈ S <;> simp [hx, T, w]
    _ = ∑' x : T, w x.val := (tsum_subtype T w).symm

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ N : ℕ)

/-- Completing the exploration with total size `N` is equivalent to choosing
fillings whose sizes add up to `N` after counting the internal vertices. -/
noncomputable def sizedFillingEquiv (hp : m.perimeter = 2 * ℓ) :
    {x : mapClasses ℓ N // (A.explore m n).Same (A.explore (Quotient.out x.val) n)} ≃
      {y : FillingTuple (m := m) A n // internalVertices (A.explore m n) +
        ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N} := by
  let E := fillingEquiv A n ℓ hp
  let C := {x : mapClasses ℓ N // (A.explore m n).Same (A.explore (Quotient.out x.val) n)}
  let F (x : C) : FiniteFibre (m := m) A n ℓ := ⟨sizedToAll ℓ N x.val, x.property⟩
  let f (x : C) : {y : FillingTuple (m := m) A n // internalVertices (A.explore m n) +
      ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N} :=
    ⟨E (F x), (fillingEquiv_vertex_count A n ℓ hp (F x)).symm.trans
      (P61.mapClass_out_constraints x.val).2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hy : E (F a) = E (F b) :=
      congrArg (fun z : {y : FillingTuple (m := m) A n // internalVertices (A.explore m n) +
        ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N} => z.val) hab
    have he := E.injective hy
    exact Subtype.ext (sizedToAll_injective ℓ N
      (congrArg (fun x : FiniteFibre (m := m) A n ℓ => x.val) he))
  · intro y
    let x := E.symm y.val
    let u := Quotient.out x.val.val
    have hux : Quotient.mk BMap.isoSetoid u = x.val.val := Quotient.out_eq _
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.val.property
    obtain ⟨hf, hu, _⟩ := P61.mapClass_out_constraints ⟨x.val.val, hk⟩
    have hn : Nat.card u.Vertex = N := by
      have he := fillingEquiv_vertex_count A n ℓ hp x
      change Nat.card u.Vertex = internalVertices (A.explore m n) +
        ∑ i, Nat.card (Quotient.out ((E x) i).val).Vertex at he
      change Nat.card u.Vertex = N
      rw [he, show E x = y.val from E.apply_symm_apply _]
      exact y.property
    let b : mapClasses ℓ N := ⟨x.val.val, u, ⟨hf, hu, hn⟩, hux⟩
    refine ⟨⟨b, x.property⟩, Subtype.ext ?_⟩
    exact E.apply_symm_apply _

/-- The probability in a size-conditioned law is the normalized restricted
sum over filling tuples. This is the finite convolution in eq:peellaw2. -/
theorem boltzmannSized_explore (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ) :
    boltzmannSized q ℓ N {u | (A.explore m n).Same (A.explore u n)} =
      tildeWeight q (A.explore m n) / partW q ℓ N *
        ∑' y : {y : FillingTuple (m := m) A n // internalVertices (A.explore m n) +
          ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N},
            ∏ i, (Quotient.out (y.val i).val).weight q := by
  rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N (exploreEvent_finiteIsoInvariant A m n)]
  let F := sizedFillingEquiv A n ℓ N hp
  have hw (x : {x : mapClasses ℓ N // (A.explore m n).Same (A.explore (Quotient.out x.val) n)}) :
      (Quotient.out x.val.val).weight q =
        tildeWeight q (A.explore m n) * ∏ i, (Quotient.out (((F x).val i).val)).weight q :=
    by
      change (Quotient.out x.val.val).weight q =
        tildeWeight q (A.explore m n) *
        ∏ i, (Quotient.out ((fillingEquiv A n ℓ hp ⟨sizedToAll ℓ N x.val, x.property⟩) i).val).weight q
      exact fillingEquiv_weight A n ℓ q hp ⟨sizedToAll ℓ N x.val, x.property⟩
  change (∑' x : {x : mapClasses ℓ N // (A.explore m n).Same (A.explore (Quotient.out x.val) n)},
    (Quotient.out x.val.val).weight q) / _ = _
  simp only [hw, ENNReal.tsum_mul_left]
  rw [F.tsum_eq (fun y => ∏ i, (Quotient.out (y.val i).val).weight q)]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Fibres of the total vertex count split into products of fixed-size
classes indexed by the filling sizes. -/
noncomputable def fillingSizeStrataEquiv {K : ℕ} (L : Fin K → ℕ) (b N : ℕ) :
    (Σ s : {s : Fin K → ℕ // b + ∑ i, s i = N}, ∀ i, mapClasses (L i) (s.val i)) ≃
      {y : (i : Fin K) → allMapClasses (L i) //
        b + ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N} := by
  let C := {s : Fin K → ℕ // b + ∑ i, s i = N}
  let D := {y : (i : Fin K) → allMapClasses (L i) //
        b + ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N}
  let E (i : Fin K) := mapClassesSigmaEquiv (L i)
  have he (i : Fin K) (a : Σ s : ℕ, mapClasses (L i) s) :
      Nat.card (Quotient.out (E i a).val).Vertex = a.1 :=
    (congrArg (fun x => Nat.card (Quotient.out x).Vertex) (mapClassesSigmaEquiv_val _ a)).trans
      (P61.mapClass_out_constraints a.2).2.2
  let F (a : Σ s : C, ∀ i, mapClasses (L i) (s.val i)) : D :=
    ⟨fun i => E i ⟨a.1.val i, a.2 i⟩, by
      change b + ∑ i, Nat.card (Quotient.out (E i ⟨a.1.val i, a.2 i⟩).val).Vertex = N
      simp only [he]
      exact a.1.property⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a a' h
    obtain ⟨s, x⟩ := a
    obtain ⟨s', x'⟩ := a'
    have h' (i : Fin K) : (⟨s.val i, x i⟩ : Σ n : ℕ, mapClasses (L i) n) =
        ⟨s'.val i, x' i⟩ :=
      (E i).injective (congrArg (fun y : D => y.val i) h)
    have hs : s = s' := Subtype.ext (funext fun i => congrArg Sigma.fst (h' i))
    subst s'
    exact congrArg (Sigma.mk s) (funext fun i => eq_of_heq (Sigma.mk.inj_iff.mp (h' i)).2)
  · intro y
    let a (i : Fin K) := (E i).symm (y.val i)
    have ha (i : Fin K) : Nat.card (Quotient.out (y.val i).val).Vertex = (a i).1 :=
      ((congrArg (fun z : allMapClasses (L i) => Nat.card (Quotient.out z.val).Vertex)
        ((E i).apply_symm_apply (y.val i))).symm.trans (he i (a i)))
    let s : C := ⟨fun i => (a i).1, by
      change b + ∑ i, (a i).1 = N
      simp only [← ha]
      exact y.property⟩
    exact ⟨⟨s, fun i => (a i).2⟩, Subtype.ext (funext fun i => (E i).apply_symm_apply _)⟩

/-- The probability in the size-conditioned law is the convolution of the
fixed-size partition functions of the holes. -/
theorem boltzmannSized_explore_convolution (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ) :
    boltzmannSized q ℓ N {u | (A.explore m n).Same (A.explore u n)} =
      tildeWeight q (A.explore m n) / partW q ℓ N *
        ∑' s : {s : Fin (A.explore m n).holes.length → ℕ //
          internalVertices (A.explore m n) + ∑ i, s i = N},
            ∏ i, partW q ((A.explore m n).holes[i].length / 2) (s.val i) := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let C := {s : Fin e.holes.length → ℕ // internalVertices e + ∑ i, s i = N}
  let F := fillingSizeStrataEquiv L (internalVertices e) N
  rw [boltzmannSized_explore A n ℓ N q hp]
  apply congrArg (tildeWeight q e / partW q ℓ N * ·)
  change (∑' y : {y : (i : Fin e.holes.length) → allMapClasses (L i) //
    internalVertices e + ∑ i, Nat.card (Quotient.out (y i).val).Vertex = N},
      ∏ i, (Quotient.out (y.val i).val).weight q) = ∑' s : C, ∏ i, partW q (L i) (s.val i)
  rw [← F.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro s
  exact tsum_fin_product (α := fun i => mapClasses (L i) (s.val i))
    (fun _ x => (Quotient.out x.val).weight q)


end GrowthFragmentationMartingales.P63
