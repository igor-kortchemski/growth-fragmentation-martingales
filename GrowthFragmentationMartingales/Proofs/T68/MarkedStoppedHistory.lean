/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatch
public import GrowthFragmentationMartingales.Proofs.P66.ContinuationCover
public import GrowthFragmentationMartingales.Proofs.T68.RestartLaw
public import GrowthFragmentationMartingales.Proofs.T68.WatchedExactMass

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- A stop recognized from the explored history and its marked slot.
Uniqueness is required on the sample space where the stop is used. -/
structure IsMarkedHistoryStop {Ω : Type*} (A : EdgePeelingAlgorithm)
    (map : Ω → BMap) (mark stop : Ω → ℕ → ℕ → Prop) : Prop where
  invariant : ∀ {w v : Ω} {n j : ℕ},
    (A.explore (map w) n).Same (A.explore (map v) n) →
      mark w n j → mark v n j → (stop w n j ↔ stop v n j)
  unique : ∀ {w : Ω} {n j n' j' : ℕ},
    mark w n j → stop w n j → mark w n' j' → stop w n' j' → n = n' ∧ j = j'
  present : ∀ {w : Ω} {n j : ℕ}, mark w n j → j < (A.explore (map w) n).holes.length

/-- The fixed-history continuation bound sums over marked stopping slots.
The representative is finite even when the map bearing the mark is infinite. -/
theorem measure_marked_stopped_history_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : EdgePeelingAlgorithm) (map : Ω → BMap) (mark stop test : Ω → ℕ → ℕ → Prop)
    (hstop : IsMarkedHistoryStop A map mark stop) (ℓ : ℕ)
    (hsupport : ∀ᵐ w ∂μ, HasFiniteApproximants (map w) ∧ (map w).perimeter = 2*ℓ)
    {ρ : ℝ≥0∞}
    (hnull : ∀ (m : BMap) [Finite m.Dart], m.perimeter = 2*ℓ → ∀ n j,
      j < (A.explore m n).holes.length →
      NullMeasurableSet {w | (A.explore m n).Same (A.explore (map w) n) ∧ mark w n j} μ)
    (hfixed : ∀ (m : BMap) [Finite m.Dart], m.perimeter = 2*ℓ → ∀ n j,
      j < (A.explore m n).holes.length →
      μ {w | ((A.explore m n).Same (A.explore (map w) n) ∧ mark w n j) ∧ test w n j} ≤
        μ {w | (A.explore m n).Same (A.explore (map w) n) ∧ mark w n j} * ρ) :
    μ {w | ∃ n j, mark w n j ∧ stop w n j ∧ test w n j} ≤
      μ {w | ∃ n j, mark w n j ∧ stop w n j} * ρ := by
  let m (x : allMapClasses ℓ) := Quotient.out x.val
  let J := {a : (ℕ × ℕ) × allMapClasses ℓ // ∃ w,
    (A.explore (m a.2) a.1.1).Same (A.explore (map w) a.1.1) ∧
      mark w a.1.1 a.1.2 ∧ stop w a.1.1 a.1.2}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let E (a : J) := {w | (A.explore (m a.val.2) a.val.1.1).Same (A.explore (map w) a.val.1.1) ∧
    mark w a.val.1.1 a.val.1.2}
  have hm (x : allMapClasses ℓ) : Finite (m x).Dart := allMapClasses_out_finite x
  have hp (x : allMapClasses ℓ) : (m x).perimeter = 2*ℓ := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k)).2.1
  have hv (u : BMap) (n : ℕ) :=
    valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  have hj (a : J) : a.val.1.2 < (A.explore (m a.val.2) a.val.1.1).holes.length := by
    obtain ⟨w, hw, hwmark, _⟩ := a.property
    exact (same_hole_count hw).symm ▸ hstop.present hwmark
  have hs (a : J) {w : Ω} (ha : w ∈ E a) : stop w a.val.1.1 a.val.1.2 := by
    obtain ⟨v, hvhist, hvmark, hvstop⟩ := a.property
    exact (hstop.invariant (same_trans (hv _ _) (same_symm (hv _ _) (hv _ _) hvhist) ha.1)
      hvmark ha.2).mp hvstop
  refine P66.measure_le_mul_of_continuation_cover E (fun a => ?_) (fun a b => ?_) ?_ ?_ (fun a => ?_)
  · let : Finite (m a.val.2).Dart := hm _
    exact hnull _ (hp _) _ _ (hj a)
  · by_cases hd : Disjoint (E a) (E b)
    · exact Or.inr hd
    · obtain ⟨w, ha, hb⟩ := not_disjoint_iff.mp hd
      have he := hstop.unique ha.2 (hs a ha) hb.2 (hs b hb)
      obtain ⟨⟨⟨n,j⟩,x⟩,hx⟩ := a
      obtain ⟨⟨⟨n',j'⟩,y⟩,hy⟩ := b
      change n = n' ∧ j = j' at he
      obtain ⟨rfl,rfl⟩ := he
      change (A.explore (m x) n).Same (A.explore (map w) n) ∧ mark w n j at ha
      change (A.explore (m y) n).Same (A.explore (map w) n) ∧ mark w n j at hb
      left
      ext z
      change ((A.explore (m x) n).Same (A.explore (map z) n) ∧ mark z n j) ↔
        ((A.explore (m y) n).Same (A.explore (map z) n) ∧ mark z n j)
      exact and_congr_left' ⟨fun h => same_trans (hv _ n)
        (same_trans (hv _ n) hb.1 (same_symm (hv _ n) (hv _ n) ha.1)) h,
        fun h => same_trans (hv _ n)
          (same_trans (hv _ n) ha.1 (same_symm (hv _ n) (hv _ n) hb.1)) h⟩
  · intro a w hw
    exact ⟨_,_,hw.2,hs a hw⟩
  · filter_upwards [hsupport] with w hw ⟨n,j,hmark,hhalt,_⟩
    obtain ⟨x,hx⟩ := P66.exists_perimeter_class_explore_same A (map w) hw.1 hw.2 n
    exact mem_iUnion.mpr ⟨⟨((n,j),x), w,hx,hmark,hhalt⟩, hx,hmark⟩
  · let : Finite (m a.val.2).Dart := hm _
    refine (measure_mono ?_).trans (hfixed _ (hp _) _ _ (hj a))
    intro w ⟨⟨n,j,hmark,hhalt,hT⟩,hw⟩
    obtain ⟨hn,hj⟩ := hstop.unique hmark hhalt hw.2 (hs a hw)
    exact ⟨hw, hn ▸ hj ▸ hT⟩

/-- The active boundary half-perimeter read from an indexed slot. -/
@[expose] noncomputable def slotHalfPerim (A : EdgePeelingAlgorithm) (u : BMap) (n j : ℕ) : ℕ :=
  (((A.explore u n).holes[j]?).map List.length).getD 0 / 2

theorem slotHalfPerim_eq_of_same {A : EdgePeelingAlgorithm} {m u : BMap} {n : ℕ}
    (hs : (A.explore m n).Same (A.explore u n)) (j : Fin (A.explore m n).holes.length) :
    slotHalfPerim A u n j.val = (A.explore m n).holes[j].length / 2 := by
  obtain ⟨f, hf⟩ := hs
  unfold slotHalfPerim
  rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
  simp

/-- An occupied slot whose filling contains infinitely many faces. -/
@[expose] def infiniteSlot (A : EdgePeelingAlgorithm) (u : BMap) (n j : ℕ) : Prop :=
  j < (A.explore u n).holes.length ∧
    ∀ d, (A.explore u n).holes[j]? = some d → (u.inside d).Infinite

/-- The infinite stopped-history bound uses Proposition 6.3 at the marked slot. -/
theorem measure_infinite_stopped_cut_le {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    (A : EdgePeelingAlgorithm) (stop : BMap → ℕ → ℕ → Prop) (G : BMap → Prop)
    (hstop : IsMarkedHistoryStop A id (fun u n j => G u ∧ infiniteSlot A u n j) stop)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hG : ∀ᵐ u ∂U ℓ, G u)
    (B : ℕ → Set BMap) (hB : ∀ k, MeasurableSet (B k)) {ρ : ℝ≥0∞}
    (hbound : ∀ k ≥ 1, U k (B k) ≤ ρ) :
    U ℓ {u | ∃ n j, (G u ∧ infiniteSlot A u n j) ∧ stop u n j ∧
      ∀ d, (A.explore u n).holes[j]? = some d →
        ∃ v ∈ B (slotHalfPerim A u n j), IsFilling d v.toRootedMap} ≤
      U ℓ {u | ∃ n j, (G u ∧ infiniteSlot A u n j) ∧ stop u n j} * ρ := by
  refine measure_marked_stopped_history_le A id (fun u n j => G u ∧ infiniteSlot A u n j) stop _ hstop ℓ ?_ ?_ ?_
  · exact (ae_hasFiniteApproximants (hU ℓ hℓ)).and (P66.ae_perimeter_infiniteBoltzmann hq A hℓ (hU ℓ hℓ))
  · intro m hm hp n j hj
    let i : Fin (A.explore m n).holes.length := ⟨j,hj⟩
    have H := nullMeasurableSet_infiniteMarkedCylinder A n hq hp (hU ℓ hℓ) i
    refine H.congr (hG.mono fun u hu => propext ?_)
    exact ⟨fun h => ⟨h.1, hu, (same_hole_count h.1) ▸ hj, h.2⟩, fun h => ⟨h.1,h.2.2.2⟩⟩
  · intro m hm hp n j hj
    let i : Fin (A.explore m n).holes.length := ⟨j,hj⟩
    let k := (A.explore m n).holes[i].length / 2
    let E := {u | (A.explore m n).Same (A.explore u n) ∧ (G u ∧ infiniteSlot A u n j)}
    let F (S : Set BMap) :=
      IndexedFillingEvent (m := m) A n i (fun s => if s = j then S else univ)
    have hE : U ℓ (F univ) = U ℓ E := by
      apply measure_congr
      filter_upwards [ae_hasFiniteApproximants (hU ℓ hℓ), hG] with u hu hg
      apply propext
      constructor
      · intro h
        exact ⟨h.1, hg, (same_hole_count h.1) ▸ hj, h.2.1⟩
      · intro h
        obtain ⟨hs, _, _, hmark⟩ := h
        have G := explore_cutGeometry A n hs hu
        refine ⟨hs,hmark,fun s d _ hd => ?_⟩
        have hd' := List.mem_of_getElem? hd
        exact ⟨G.filling hd', by simp, G.isFilling hd'⟩
    have hk : 1 ≤ k := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem hj)
    calc
      _ ≤ U ℓ (F (B k)) := by
        apply measure_mono_ae
        filter_upwards [ae_hasFiniteApproximants (hU ℓ hℓ)] with u hu ⟨⟨hs,_,_,hmark⟩,htest⟩
        have G := explore_cutGeometry A n hs hu
        refine ⟨hs,hmark,fun s d _ hd => ?_⟩
        by_cases he : s = j
        · subst s
          have H : slotHalfPerim A u n j = k := slotHalfPerim_eq_of_same hs i
          rw [H] at htest
          simpa using htest d hd
        · have hd' := List.mem_of_getElem? hd
          exact ⟨G.filling hd', by simp [he], G.isFilling hd'⟩
      _ = U ℓ E * U k (B k) := by
        rw [show U ℓ (F (B k)) = U ℓ (F univ) * U k (B k) from
          measure_infinite_restart hq A hp n i U hU (hB k), hE]
      _ ≤ U ℓ E * ρ := mul_le_mul_right (hbound k hk) _

/-- An occupied slot whose filling contains the visible distinguished point. -/
@[expose] def pointedSlot (A : EdgePeelingAlgorithm) (u : PMap) (n j : ℕ) : Prop :=
  j < (A.explore u.map n).holes.length ∧ PointedInHole A n j univ u

/-- The pointed stopped-history bound uses Proposition 6.3 at the marked slot. -/
theorem measure_pointed_stopped_cut_le {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (stop : PMap → ℕ → ℕ → Prop) (G : PMap → Prop)
    (hstop : IsMarkedHistoryStop A PMap.map (fun u n j => G u ∧ pointedSlot A u n j) stop)
    (ℓ : ℕ) (hG : ∀ᵐ u ∂pointedBoltzmannLaw q ℓ, G u)
    (B : ℕ → Set PMap) (hB : ∀ k, PMap.IsIsoInvariant (B k)) {ρ : ℝ≥0∞}
    (hbound : ∀ k ≥ 1, pointedBoltzmannLaw q k (B k) ≤ ρ) :
    pointedBoltzmannLaw q ℓ {u | ∃ n j, (G u ∧ pointedSlot A u n j) ∧ stop u n j ∧
      PointedInHole A n j (B (slotHalfPerim A u.map n j)) u} ≤
      pointedBoltzmannLaw q ℓ {u | ∃ n j, (G u ∧ pointedSlot A u n j) ∧ stop u n j} * ρ := by
  refine measure_marked_stopped_history_le A PMap.map (fun u n j => G u ∧ pointedSlot A u n j) stop _ hstop ℓ ?_ ?_ ?_
  · filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ, ae_pointedBoltzmann_perimeter q ℓ]
      with u hu hp
    let : Finite u.map.Dart := hu
    exact ⟨finite_hasFiniteApproximants u.map,hp⟩
  · intros
    exact MeasurableSet.nullMeasurableSet (by trivial)
  · intro m hm hp n j hj
    let i : Fin (A.explore m n).holes.length := ⟨j,hj⟩
    let k := (A.explore m n).holes[i].length / 2
    let E (S : Set PMap) := {u | (A.explore m n).Same (A.explore u.map n) ∧ PointedInHole A n j S u}
    have hE : E univ =ᵐ[pointedBoltzmannLaw q ℓ]
        {u | (A.explore m n).Same (A.explore u.map n) ∧ (G u ∧ pointedSlot A u n j)} :=
      hG.mono fun u hu => propext ⟨fun h => ⟨h.1,hu,(same_hole_count h.1) ▸ hj,h.2⟩,
        fun h => ⟨h.1,h.2.2.2⟩⟩
    have hk : 1 ≤ k := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem hj)
    calc
      _ ≤ pointedBoltzmannLaw q ℓ (E (B k)) := by
        apply measure_mono
        rintro u ⟨⟨hs,_⟩,htest⟩
        have H : slotHalfPerim A u.map n j = k := slotHalfPerim_eq_of_same hs i
        rw [H] at htest
        exact ⟨hs,htest⟩
      _ = pointedBoltzmannLaw q ℓ (E univ) * pointedBoltzmannLaw q k (B k) :=
        measure_pointed_restart hq A hp n i (hB k)
      _ ≤ _ := by rw [measure_congr hE]; exact mul_le_mul_right (hbound k hk) _

end GrowthFragmentationMartingales.T68
