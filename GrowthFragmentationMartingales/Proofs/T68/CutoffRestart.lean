/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.UpperFrontier
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Histories
public import GrowthFragmentationMartingales.Proofs.T68.StoppedHistory

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- At a stopped finite history, a union of tests of the restarted
fillings is bounded by the sum of the individual filling probabilities. -/
theorem measure_ordinary_stopped_any_cut_le {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (S : BMap → ℕ → Prop)
    (hinv : ∀ {m u : BMap} [Finite m.Dart] {n : ℕ}, (A.explore m n).Same (A.explore u n) → (S m n ↔ S u n))
    (hunique : ∀ {u : BMap} {n n' : ℕ}, S u n → S u n' → n = n')
    (ℓ : ℕ) (B : ℕ → Set BMap) (hB : ∀ p, MeasurableSet (B p)) {ρ : ℝ≥0∞}
    (hbound : ∀ (v : BMap) (n : ℕ), Finite v.Dart → v.perimeter = 2*ℓ → S v n →
      (∑ j : Fin (A.explore v n).holes.length,
        boltzmannLaw q ((A.explore v n).holes[j].length / 2)
          (B ((A.explore v n).holes[j].length / 2))) ≤ ρ) :
    boltzmannLaw q ℓ {u | ∃ n, S u n ∧
        ∃ (H : CutGeometry (A.explore u n)) (d : List u.Dart) (hd : d ∈ (A.explore u n).holes),
          H.filling hd ∈ B (d.length / 2)} ≤ boltzmannLaw q ℓ {u | ∃ n, S u n} * ρ := by
  let μ := boltzmannLaw q ℓ
  let Bad := {u | ∃ n, S u n ∧
        ∃ (H : CutGeometry (A.explore u n)) (d : List u.Dart) (hd : d ∈ (A.explore u n).holes),
          H.filling hd ∈ B (d.length / 2)}
  let v (x : allMapClasses ℓ) := Quotient.out x.val
  let J := {a : ℕ × allMapClasses ℓ // S (v a.2) a.1}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let E (a : J) := InfBoltzmann.historyEvent A a.val.1 a.val.2
  have hv (x : allMapClasses ℓ) : Finite (v x).Dart := allMapClasses_out_finite x
  have hp (x : allMapClasses ℓ) : (v x).perimeter = 2*ℓ := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val,hk⟩ : mapClasses ℓ k)).2.1
  have valid (u : BMap) (n : ℕ) :=
    valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  change μ Bad ≤ _
  refine P66.measure_le_mul_of_continuation_cover E (fun a => ?_) (fun a b => ?_) ?_ ?_ (fun a => ?_)
  · exact (InfBoltzmann.measurableSet_history A a.val.1 ℓ ⟨E a,mem_range_self _⟩).nullMeasurableSet
  · by_cases hd : Disjoint (E a) (E b)
    · exact Or.inr hd
    · obtain ⟨u,ha,hb⟩ := not_disjoint_iff.mp hd
      let : Finite (v a.val.2).Dart := hv _
      let : Finite (v b.val.2).Dart := hv _
      have h := hunique ((hinv (m := v a.val.2) ha).mp a.property) ((hinv (m := v b.val.2) hb).mp b.property)
      obtain ⟨⟨n,x⟩,hx⟩ := a
      obtain ⟨⟨n',y⟩,hy⟩ := b
      change n = n' at h
      subst n'
      change (A.explore (v x) n).Same (A.explore u n) at ha
      change (A.explore (v y) n).Same (A.explore u n) at hb
      left
      ext w
      exact ⟨fun hw => same_trans (valid _ n)
        (same_trans (valid _ n) hb (same_symm (valid _ n) (valid _ n) ha)) hw,
        fun hw => same_trans (valid _ n)
          (same_trans (valid _ n) ha (same_symm (valid _ n) (valid _ n) hb)) hw⟩
  · intro a u hu
    let : Finite (v a.val.2).Dart := hv _
    exact ⟨_,(hinv hu).mp a.property⟩
  · filter_upwards [P64.ae_exists_positive_class q ℓ] with u ⟨x,_,hu⟩ ⟨n,hs,_⟩
    let : Finite (v x).Dart := hv x
    have H := explore_same_of_finiteIso A hu n
    exact mem_iUnion.mpr ⟨⟨(n,x),(hinv H).mpr hs⟩,H⟩
  · let m := v a.val.2
    let n := a.val.1
    let : Finite m.Dart := hv _
    let I := Fin (A.explore m n).holes.length
    let p (i : I) := (A.explore m n).holes[i].length / 2
    let F (i : I) := {u | (A.explore m n).Same (A.explore u n) ∧
      ∀ d, (A.explore u n).holes[i.val]? = some d →
        ∃ (H : CutGeometry (A.explore u n)) (hd : d ∈ (A.explore u n).holes),
          H.filling hd ∈ B (p i)}
    have hsub : Bad ∩ E a ⊆ ⋃ i, F i := by
      intro u ⟨⟨n',hstop,H,d,hd,htest⟩,hhist⟩
      have hn : n' = n := hunique hstop ((hinv hhist).mp a.property)
      subst n'
      obtain ⟨f,hf⟩ := hhist
      have hm : d ∈ ((A.explore m n).holes.map (List.map (across f))) := by
        rw [← hf.holes]
        exact hd
      obtain ⟨b,hb,hbd⟩ := List.mem_map.mp hm
      obtain ⟨j,hj,hjb⟩ := List.getElem_of_mem hb
      let i : I := ⟨j,hj⟩
      have hget : (A.explore u n).holes[i.val]? = some d := by
        rw [hf.holes,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,hjb,hbd]
      refine mem_iUnion.mpr ⟨i,⟨f,hf⟩,fun d' hd' => ?_⟩
      have he := Option.some.inj (hd'.symm.trans hget)
      subst d'
      have hlen : d.length / 2 = p i := by
        change d.length / 2 = (A.explore m n).holes[j].length / 2
        rw [← hbd,List.length_map,hjb]
      exact ⟨H,hd,hlen ▸ htest⟩
    calc
      _ ≤ μ (⋃ i, F i) := measure_mono hsub
      _ ≤ ∑' i, μ (F i) := measure_iUnion_le _
      _ = μ (E a) * (∑ i, boltzmannLaw q (p i) (B (p i))) := by
        rw [tsum_fintype,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact measure_ordinary_restart_cut hq A (hp _) n i (hB (p i))
      _ ≤ μ (E a) * ρ := mul_le_mul_right (hbound m n (hv _) (hp _) a.property) _

/-- The first exploration state with no further peel is determined by
the revealed history. -/
theorem first_halt_iff_of_same {A : EdgePeelingAlgorithm} {m u : BMap} {n : ℕ}
    [Finite m.Dart] (h : (A.explore m n).Same (A.explore u n)) :
    (A.next m (A.explore m n) = none ∧ ∀ j < n, A.next m (A.explore m j) ≠ none) ↔
      (A.next u (A.explore u n) = none ∧ ∀ j < n, A.next u (A.explore u j) ≠ none) := by
  have H (j : ℕ) (hj : j ≤ n) : A.next u (A.explore u j) = none ↔ A.next m (A.explore m j) = none := by
    obtain ⟨f,hf⟩ := InfBoltzmann.explore_same_prefix A hj h
    rw [A.next_eq m u _ _ f (explore_reachable A m j) (explore_reachable A u j) hf,
      Option.map_eq_none_iff]
  exact ⟨fun ⟨hn,hs⟩ => ⟨(H n le_rfl).mpr hn,fun j hj => (H j hj.le).not.mpr (hs j hj)⟩,
    fun ⟨hn,hs⟩ => ⟨(H n le_rfl).mp hn,fun j hj => (H j hj.le).not.mp (hs j hj)⟩⟩

/-- The entire rectangle of fillings at the first halt of the cutoff
exploration has the product law conditional on the stopped history. -/
theorem measure_ordinary_cutoff_restart_fillings
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (cutoff : ℕ) {m : BMap} [Finite m.Dart] (n ℓ : ℕ) (hp : m.perimeter = 2*ℓ)
    (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    let C := cutoffLayerAlgorithm cutoff
    (C.next m (C.explore m n) = none ∧ (∀ j < n, C.next m (C.explore m j) ≠ none)) →
    boltzmannLaw q ℓ {u | (C.explore m n).Same (C.explore u n) ∧
      (C.next u (C.explore u n) = none ∧ (∀ j < n, C.next u (C.explore u j) ≠ none)) ∧
      HolesFilledIn (C.explore u n) B ∅} =
      boltzmannLaw q ℓ {u | (C.explore m n).Same (C.explore u n)} *
        ∏ i : Fin (C.explore m n).holes.length,
          boltzmannLaw q ((C.explore m n).holes[i].length / 2) (B i) := by
  intro C hstop
  have he : {u : BMap | (C.explore m n).Same (C.explore u n) ∧
      (C.next u (C.explore u n) = none ∧ (∀ j < n, C.next u (C.explore u j) ≠ none)) ∧
      HolesFilledIn (C.explore u n) B ∅} =
    {u : BMap | (C.explore m n).Same (C.explore u n) ∧ HolesFilledIn (C.explore u n) B ∅} := by
    ext u
    exact ⟨fun ⟨hh,_,hB'⟩ => ⟨hh,hB'⟩,
      fun ⟨hh,hB'⟩ => ⟨hh,(first_halt_iff_of_same hh).mp hstop,hB'⟩⟩
  rw [he]
  exact boltzmannLaw_explore_fillings hq C n ℓ hp B hB

/-- If the sum of the upper harmonic masses of the frozen fillings is
at most `budget`, the probability that any individual restarted filling
ever has upper frontier mass `threshold` is at most `budget / threshold`. -/
theorem measure_ordinary_cutoff_any_filling_upperFrontier_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (cutoff : ℕ)
    (A : EdgePeelingAlgorithm) {budget threshold : ℝ} (ht : 0 < threshold) :
    let C := cutoffLayerAlgorithm cutoff
    boltzmannLaw q ℓ {u | ∃ n, C.next u (C.explore u n) = none ∧
      (∀ j < n, C.next u (C.explore u j) ≠ none) ∧ upperFrontierMass q γ C n u ≤ budget ∧
      ∃ (H : CutGeometry (C.explore u n)) (d : List u.Dart) (hd : d ∈ (C.explore u n).holes),
        ∃ i, threshold ≤ upperFrontierMass q γ A i (H.filling hd)} ≤
      ENNReal.ofReal (budget / threshold) := by
  let C := cutoffLayerAlgorithm cutoff
  let E : Set BMap := {u | ∃ i, threshold ≤ upperFrontierMass q γ A i u}
  let B (p : ℕ) := toMeasurable (boltzmannLaw q p) E
  let S (u : BMap) (n : ℕ) :=
    (C.next u (C.explore u n) = none ∧ ∀ j < n, C.next u (C.explore u j) ≠ none) ∧
      upperFrontierMass q γ C n u ≤ budget
  have hB (p : ℕ) : MeasurableSet (B p) := measurableSet_toMeasurable _ _
  have htest {p : ℕ} (hp : 0 < p) :
      boltzmannLaw q p (B p) ≤ ENNReal.ofReal (fUp q γ p / threshold) := by
    rw [show B p = toMeasurable (boltzmannLaw q p) E from rfl,measure_toMeasurable]
    exact measure_upperFrontier_sup_le hq A hp ht
  have hinv {m u : BMap} [Finite m.Dart] {n : ℕ} (h : (C.explore m n).Same (C.explore u n)) :
      S m n ↔ S u n := by
    unfold S
    rw [upperFrontierMass_eq_of_same h]
    exact and_congr_left' (first_halt_iff_of_same h)
  have hunique {u : BMap} {n j : ℕ} (hn : S u n) (hj : S u j) : n = j := by
    rcases lt_trichotomy n j with hl | h | hr
    · exact (hj.1.2 n hl hn.1.1).elim
    · exact h
    · exact (hn.1.2 j hr hj.1.1).elim
  have H := measure_ordinary_stopped_any_cut_le hq C S hinv hunique ℓ B hB
    (ρ := ENNReal.ofReal (budget / threshold)) (fun v n _ _ hs => by
      let p (j : Fin (C.explore v n).holes.length) := (C.explore v n).holes[j].length / 2
      have hp (j : Fin (C.explore v n).holes.length) : 0 < p j :=
        hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos v) (explore_reachable C v n))
          (List.getElem_mem j.isLt)
      calc
        _ ≤ ∑ j : Fin (C.explore v n).holes.length, ENNReal.ofReal (fUp q γ (p j) / threshold) :=
          Finset.sum_le_sum (fun j _ => htest (hp j))
        _ = ENNReal.ofReal (upperFrontierMass q γ C n v / threshold) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (fUp_positive hq (hp j)).le ht.le),
            ← Finset.sum_div]
          unfold upperFrontierMass
          rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
          simp only [p,Fin.getElem_fin]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hs.2 ht.le))
  refine (measure_mono ?_).trans (H.trans ?_)
  · rintro u ⟨n,hn,hs,hm,G,d,hd,i,hi⟩
    exact ⟨n,⟨⟨hn,hs⟩,hm⟩,G,d,hd,subset_toMeasurable _ _ ⟨i,hi⟩⟩
  · let : IsProbabilityMeasure (boltzmannLaw q ℓ) := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
    exact (mul_le_mul_left (show boltzmannLaw q ℓ {u | ∃ n, S u n} ≤ 1 from prob_le_one)
      _).trans_eq (one_mul _)

end GrowthFragmentationMartingales.T68
