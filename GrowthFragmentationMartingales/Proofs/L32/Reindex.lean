/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.Subtree
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

/-- Measurably selecting distinct coordinates of an independent product by using
an external parameter preserves the product law and independence of the parameter. -/
theorem map_prod_reindex {A E I J : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (P : Measure A) (ν : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (r : A → I → J) (hr : ∀ i, Measurable (fun a => r a i))
    (hinj : ∀ a, Function.Injective (r a)) :
    (P.prod (Measure.infinitePi fun _ : J => ν)).map
        (fun p => (p.1, fun i => p.2 (r p.1 i))) =
      P.prod (Measure.infinitePi fun _ : I => ν) := by
  let T (p : A × (J → E)) := (p.1, fun i => p.2 (r p.1 i))
  have he : Measurable (fun p : (J → E) × J => p.1 p.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  have hm : Measurable T :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i => he.comp
      (measurable_snd.prodMk ((hr i).comp measurable_fst)))
  let R := Measure.infinitePi fun _ : J => ν
  let S := Measure.infinitePi fun _ : I => ν
  change (P.prod R).map T = P.prod S
  ext U hU
  rw [Measure.map_apply hm hU, Measure.prod_apply (hm hU), Measure.prod_apply hU]
  apply lintegral_congr
  intro a
  have hmap : R.map (fun f i => f (r a i)) = S :=
    Measure.map_infinitePi_infinitePi_of_inj (hinj a)
  have hm' : Measurable (fun (f : J → E) i => f (r a i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (r a i)
  rw [← hmap, Measure.map_apply hm' (measurable_prodMk_left hU)]
  rfl

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
  {ξ : Ω → Path} {ξ' : Ω' → Path} {ζ : Ω → ℝ≥0∞} {ζ' : Ω' → ℝ≥0∞}

/-- Same characteristics determine the joint law of a path and its killing time. -/
theorem driverPairLaw_eq (h : IsDriver c ξ ζ μ) (h' : IsDriver c ξ' ζ' μ') :
    μ.map (fun w => (ξ w, ζ w)) = μ'.map (fun w => (ξ' w, ζ' w)) := by
  let := h.isProbabilityMeasure
  let := h'.isProbabilityMeasure
  have hn : μ.map ζ = μ'.map ζ' := by
    refine ext_of_generate_finite (range Ioi)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi (α := ℝ≥0∞)))
      isPiSystem_Ioi ?_ ?_
    · rintro _ ⟨b, rfl⟩
      rw [Measure.map_apply h.measurable_lifetime measurableSet_Ioi,
        Measure.map_apply h'.measurable_lifetime measurableSet_Ioi]
      by_cases hb : b = ⊤
      · simp [hb]
      · rw [← ENNReal.coe_toNNReal hb]
        exact (h.lifetime_gt b.toNNReal).trans (h'.lifetime_gt b.toNNReal).symm
    · simp
  have hm : Measurable ξ := measurable_pi_iff.mpr h.measurable
  have hm' : Measurable ξ' := measurable_pi_iff.mpr h'.measurable
  rw [h.indepFun_lifetime.symm.map_prod_eq_prod_map_map hm.aemeasurable h.measurable_lifetime.aemeasurable,
    h'.indepFun_lifetime.symm.map_prod_eq_prod_map_map hm'.aemeasurable h'.measurable_lifetime.aemeasurable,
    driverPathLaw_eq h h', hn]

/-- The driving family is a product of identical driver-pair laws. -/
theorem map_cellDriving_iid {X : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c X L μ) :
    μ.map (fun w u => (X w u, L w u)) =
      Measure.infinitePi (fun _ : Ulam => μ.map (fun w => (X w [], L w []))) := by
  rw [map_cellDriving h]
  congr 1
  funext u
  exact driverPairLaw_eq (h.isDriver u) (h.isDriver [])

/-- The value at the root and the arrays over all its daughter subtrees
have the product law for independent identically distributed coordinates. -/
theorem map_root_daughterRows {E : Type*} [MeasurableSpace E] {D : Ω → Ulam → E}
    (hD : ∀ u, Measurable (fun w => D w u))
    (hind : iIndepFun (fun u w => D w u) μ)
    (hlaw : ∀ u, μ.map (fun w => D w u) = μ.map (fun w => D w [])) :
    μ.map (fun w => (D w [], fun (j : ℕ) (u : Ulam) => D w (u ++ [j]))) =
      (μ.map (fun w => D w [])).prod
        (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ.map (fun w => D w [])) := by
  let := hind.isProbabilityMeasure
  let Q := μ.map (fun w => D w [])
  let p (u : ℕ × Ulam) := u.2 ++ [u.1]
  have hp : Function.Injective p := by
    intro i j hij
    have hh := congrArg List.reverse hij
    simp only [p, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hh
    exact Prod.ext hh.1 (List.reverse_injective hh.2)
  have hflat : μ.map (fun w u => D w (p u)) = Measure.infinitePi (fun _ : ℕ × Ulam => Q) := by
    rw [(hind.precomp hp).map_fun_eq_infinitePi_map (fun u => hD (p u))]
    congr 1
    funext u
    exact hlaw (p u)
  let ec := MeasurableEquiv.curry ℕ Ulam E
  let I : Set Ulam := {[]}
  let root : I := ⟨[], rfl⟩
  let q (j : ℕ × Ulam) : range p := ⟨p j, mem_range_self j⟩
  have hblocks : Disjoint I (range p) := by
    apply Set.disjoint_left.mpr
    intro u hu
    change u = [] at hu
    subst u
    rintro ⟨v, h⟩
    simp [p] at h
  have hq : Measurable (fun F : range p → E => ec (fun j => F (q j))) :=
    ec.measurable.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (q j))
  have hi : IndepFun (fun w => D w []) (fun w j u => D w (u ++ [j])) μ :=
    (hind.indepFun_set _ _ hblocks hD).comp (measurable_pi_apply root) hq
  have hm : Measurable (fun w j u => D w (u ++ [j])) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u => hD (u ++ [j])
  rw [hi.map_prod_eq_prod_map_map (hD []).aemeasurable hm.aemeasurable]
  change Q.prod (μ.map (ec ∘ fun w u => D w (p u))) = _
  rw [← Measure.map_map ec.measurable (measurable_pi_iff.mpr fun u => hD (p u)),
    hflat, Measure.infinitePi_map_curry (fun _ _ => Q)]

/-- All daughter subtrees jointly have the product of the original cell-driving
law, and this array is independent of the mother driver. -/
theorem map_root_daughterDrivers {X : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c X L μ) :
    μ.map (fun w => ((X w [], L w []), fun (j : ℕ) (u : Ulam) => (X w (u ++ [j]), L w (u ++ [j])))) =
      (μ.map (fun w => (X w [], L w []))).prod
        (Measure.infinitePi fun _ : ℕ => μ.map (fun w u => (X w u, L w u))) := by
  rw [map_cellDriving_iid h]
  exact map_root_daughterRows
    (fun u => (measurable_pi_iff.mpr (h.isDriver u).measurable).prodMk
      (h.isDriver u).measurable_lifetime)
    h.indep (fun u => driverPairLaw_eq (h.isDriver u) (h.isDriver []))

end GrowthFragmentationMartingales.N6
