/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SizedLaw
public import PlanarMapsGrowthFragmentations.Uipt.ProjectiveLaw
public import PlanarMapsGrowthFragmentations.Uipt.AgreeUpTo

@[expose] public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations
open UIPT
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

private theorem finite_near (T : BMap) (r : ℕ) : Finite (near T.toRootedMap r) := by
  obtain ⟨V, hV, h⟩ := T.planar r
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h
  let : Finite V.Dart := hV.1
  exact Finite.of_injective (fun d : near T.toRootedMap r => f.darts d.val)
    (fun d e he => Subtype.ext (f.bij.injOn d.property e.property he))

private abbrev BallCode (m : ℕ) := Fin m × (Fin m → Fin m) × (Fin m → Option (Fin m))

private noncomputable def encodeBall {r m : ℕ} {T : RootedMap}
    (e : near T r ≃ Fin m) : BallCode m :=
  ⟨e ⟨T.root, root_near T r⟩,
    fun i => e ⟨T.vertex (e.symm i).val, vertex_near (e.symm i).property⟩,
    fun i => if h : T.edge (e.symm i).val ∈ near T r
      then some (e ⟨T.edge (e.symm i).val, h⟩) else none⟩

private theorem agrees_of_code_eq {r m k : ℕ} {T V : RootedMap}
    (e : near T r ≃ Fin m) (g : near V r ≃ Fin k)
    (h : Sigma.mk (β := BallCode) m (encodeBall e) = ⟨k, encodeBall g⟩) :
    T.AgreeUpTo r V := by
  have he : m = k := congrArg Sigma.fst h
  subst k
  have hdata : encodeBall e = encodeBall g := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  let b := e.trans g.symm
  let f (d : T.Dart) : V.Dart := if hd : d ∈ near T r then (b ⟨d, hd⟩).val else V.root
  have hf {d : T.Dart} (hd : d ∈ near T r) : f d = (b ⟨d, hd⟩).val := dite_eq_left hd
  refine ⟨f, ⟨fun d hd => hf hd ▸ (b ⟨d, hd⟩).property, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd d' hd' hdd'
    rw [hf hd, hf hd'] at hdd'
    exact congrArg Subtype.val (b.injective (Subtype.ext hdd'))
  · intro d hd
    let x := b.symm ⟨d, hd⟩
    exact ⟨x.val, x.property, by rw [hf x.property, b.apply_symm_apply]⟩
  · rw [hf (root_near T r)]
    have hr := congrArg Prod.fst hdata
    change e ⟨T.root, root_near T r⟩ = g ⟨V.root, root_near V r⟩ at hr
    change (g.symm (e ⟨T.root, root_near T r⟩)).val = V.root
    rw [hr, g.symm_apply_apply]
  · intro d hd
    rw [hf hd, hf (vertex_near hd)]
    have hrot := congrFun (congrArg (fun c : BallCode m => c.2.1) hdata) (e ⟨d, hd⟩)
    simp only [encodeBall, Equiv.symm_apply_apply] at hrot
    change (g.symm (e ⟨T.vertex d, vertex_near hd⟩)).val =
      V.vertex (g.symm (e ⟨d, hd⟩)).val
    rw [hrot, g.symm_apply_apply]
  · intro d hd d' hd'
    rw [hf hd, hf hd']
    have hedge := congrFun (congrArg (fun c : BallCode m => c.2.2) hdata) (e ⟨d, hd⟩)
    simp only [encodeBall, Equiv.symm_apply_apply] at hedge
    have test (x : T.Dart) (hx : x ∈ near T r) :
        (if h : T.edge d ∈ near T r then some (e ⟨T.edge d, h⟩) else none) =
          some (e ⟨x, hx⟩) ↔ T.edge d = x := by
      split
      · exact ⟨fun h => congrArg Subtype.val (e.injective (Option.some.inj h)),
          fun h => congrArg (fun x => some (e x)) (Subtype.ext h)⟩
      · rename_i hn
        exact ⟨fun h => by contradiction, fun h => (hn (h.symm ▸ hx)).elim⟩
    have test' (x : V.Dart) (hx : x ∈ near V r) :
        (if h : V.edge (b ⟨d, hd⟩).val ∈ near V r then
          some (g ⟨V.edge (b ⟨d, hd⟩).val, h⟩) else none) =
          some (g ⟨x, hx⟩) ↔ V.edge (b ⟨d, hd⟩).val = x := by
      split
      · exact ⟨fun h => congrArg Subtype.val (g.injective (Option.some.inj h)),
          fun h => congrArg (fun x => some (g x)) (Subtype.ext h)⟩
      · rename_i hn
        exact ⟨fun h => by contradiction, fun h => (hn (h.symm ▸ hx)).elim⟩
    rw [← test d' hd', ← test' (b ⟨d', hd'⟩).val (b ⟨d', hd'⟩).property]
    change _ = some (e ⟨d', hd'⟩) ↔ _ = some (g (g.symm (e ⟨d', hd'⟩)))
    rw [g.apply_symm_apply, hedge]
    rfl

/-- The equivalence relation identifying equal rooted balls at radius `r`. -/
def allBallSetoid (r : ℕ) : Setoid BMap :=
  ⟨fun T V => T.toRootedMap.AgreeUpTo r V.toRootedMap,
    ⟨fun _ => (agreeUpTo_equivalence r).refl _, fun h => (agreeUpTo_equivalence r).symm h,
      fun h₁ h₂ => (agreeUpTo_equivalence r).trans h₁ h₂⟩⟩

instance countable_allBalls (r : ℕ) : Countable (Quotient (allBallSetoid r)) := by
  let code (b : Quotient (allBallSetoid r)) : Σ m, BallCode m :=
    let : Finite (near b.out.toRootedMap r) := finite_near b.out r
    let e := Finite.equivFin (near b.out.toRootedMap r)
    ⟨_, encodeBall e⟩
  apply Function.Injective.countable (f := code)
  intro b c h
  rw [← Quotient.out_eq b, ← Quotient.out_eq c]
  exact Quotient.sound (agrees_of_code_eq _ _ h)

/-- The maps with the same radius-`r` ball as a reference map. -/
def mapCylinder (r : ℕ) (u : BMap) : Set BMap :=
  {v | u.toRootedMap.AgreeUpTo r v.toRootedMap}

/-- Each fixed-radius invariant set is measurable, by encoding finite balls on finite types. -/
theorem measurableSet_of_ball_invariant {S : Set BMap} (r : ℕ)
    (hinv : ∀ T V : BMap, T.toRootedMap.AgreeUpTo r V.toRootedMap →
      (T ∈ S ↔ V ∈ S)) : MeasurableSet S := by
  let Q := Quotient (allBallSetoid r)
  have he : S = ⋃ b : {b : Q // b.out ∈ S}, mapCylinder r b.val.out := by
    ext T
    simp only [mem_iUnion]
    constructor
    · intro h
      let b : Q := Quotient.mk _ T
      have hb : b.out.toRootedMap.AgreeUpTo r T.toRootedMap :=
        Quotient.exact (s := allBallSetoid r) (Quotient.out_eq b)
      exact ⟨⟨b, (hinv _ _ hb).mpr h⟩, hb⟩
    · rintro ⟨b, hb⟩
      exact (hinv _ _ hb).mp b.property
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    MeasurableSpace.measurableSet_generateFrom ⟨r, b.val.out, rfl⟩

/-- The normalized size law has mass at most one, including sizes with
zero partition coefficient. -/
theorem boltzmannSized_univ_le_one (q : ℕ → ℝ≥0) (ℓ N : ℕ) :
    boltzmannSized q ℓ N univ ≤ 1 := by
  rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N (S := univ) (by intro u v hu huv; simp)]
  change (∑' x : (univ : Set (mapClasses ℓ N)), (Quotient.out x.val.val).weight q) / _ ≤ _
  have hsum : (∑' x : (univ : Set (mapClasses ℓ N)), (Quotient.out x.val.val).weight q) =
      partW q ℓ N :=
    (Equiv.Set.univ (mapClasses ℓ N)).tsum_eq (fun x => (Quotient.out x.val).weight q)
  rw [hsum]
  simpa only [div_eq_mul_inv, mul_comm] using ENNReal.inv_mul_le_one (partW q ℓ N)

/-- Fixed-radius events pass to a local Boltzmann limit. Countability of
the ball partition permits summation over its cylinders. -/
theorem tendsto_boltzmannSized_of_ball_invariant {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) {S : Set BMap} (r : ℕ)
    (hinv : ∀ u v : BMap, u.toRootedMap.AgreeUpTo r v.toRootedMap →
      (u ∈ S ↔ v ∈ S)) :
    Tendsto (fun N => boltzmannSized q ℓ N S) atTop (𝓝 (μ S)) := by
  let Q := Quotient (allBallSetoid r)
  let G (b : Q) : Set BMap := {u | RootedMap.AgreeUpTo r b.out.toRootedMap u.toRootedMap}
  let W : Set Q := {b | b.out ∈ S}
  let : IsProbabilityMeasure μ := hμ.1
  have hm (b : Q) : MeasurableSet (G b) :=
    MeasurableSpace.measurableSet_generateFrom ⟨r, b.out, rfl⟩
  have hd : Pairwise (fun i j => Disjoint (G i) (G j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hi hj
    apply hij
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (s := allBallSetoid r)
      ((agreeUpTo_equivalence r).trans hi ((agreeUpTo_equivalence r).symm hj))
  have hu : (⋃ b : Q, G b) = univ := by
    apply Set.eq_univ_of_forall
    intro u
    let b : Q := Quotient.mk _ u
    exact mem_iUnion.mpr ⟨b, Quotient.exact (s := allBallSetoid r) (Quotient.out_eq b)⟩
  have hs : S = ⋃ b : W, G b.val := by
    ext u
    constructor
    · intro hu
      let b : Q := Quotient.mk _ u
      have hb : u ∈ G b := Quotient.exact (s := allBallSetoid r) (Quotient.out_eq b)
      exact mem_iUnion.mpr ⟨⟨b, (hinv _ _ hb).mpr hu⟩, hb⟩
    · intro hu
      obtain ⟨b, hb⟩ := mem_iUnion.mp hu
      exact (hinv _ _ hb).mp b.property
  have hsummation (ν : Measure BMap) :
      ν S = ∑' b, W.indicator (fun c => ν (G c)) b := by
    rw [hs, measure_iUnion (fun _ _ h => hd (fun hv => h (Subtype.ext hv))) (fun b => hm b.val)]
    exact tsum_subtype W (fun b => ν (G b))
  have hsum (N : ℕ) : ∑' b : Q, boltzmannSized q ℓ N (G b) ≤ 1 := by
    rw [← measure_iUnion hd hm, hu]
    exact boltzmannSized_univ_le_one q ℓ N
  have hmass : (∑' b : Q, μ (G b)) = 1 := by
    rw [← measure_iUnion hd hm, hu, measure_univ]
  have hlim := tendsto_tsum_indicator_of_tendsto
    (fun N b => boltzmannSized q ℓ N (G b)) (fun b => μ (G b)) hsum hmass
    (fun b => hμ.2 r b.out) W
  rw [← hsummation μ] at hlim
  exact hlim.congr fun N => (hsummation (boltzmannSized q ℓ N)).symm

end GrowthFragmentationMartingales.P63
