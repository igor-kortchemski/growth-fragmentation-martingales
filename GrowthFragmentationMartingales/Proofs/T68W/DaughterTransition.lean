/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterBudget

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- At a given global offset, the selected dart hits the chosen daughter
or a descendant of it. -/
@[expose] def DaughterHit (A : EdgePeelingAlgorithm) (m : BMap) (birth slot i : ℕ) : Prop :=
  ∃ b d, daughterAt A m birth slot i = some b ∧
    A.next m (A.explore m (birth+i)) = some d ∧ d ∈ b

theorem daughterHit_iff_of_historyIso {A : EdgePeelingAlgorithm} {m u : BMap} [Finite m.Dart]
    {birth slot i N : ℕ} (hi : birth+i ≤ N) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m N) (A.explore u N)) :
    DaughterHit A m birth slot i ↔ DaughterHit A u birth slot i := by
  let g := across f
  let H := P66.peelHistoryMap_of_historyIso A hf
  unfold DaughterHit
  rw [daughterAt_map hi hf, H.next _ hi]
  cases hb : daughterAt A m birth slot i with
  | none => simp
  | some b =>
    cases hd : A.next m (A.explore m (birth+i)) with
    | none => simp
    | some d =>
      simp only [Option.map_some,Option.some.injEq]
      have he := H.mem_map_iff hi hd (daughterAt_mem A m birth slot i hb)
      exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => ⟨_,_,rfl,rfl,he.mpr h⟩,
        fun ⟨_,_,rfl,rfl,h⟩ => ⟨_,_,rfl,rfl,he.mp h⟩⟩

/-- A terminal history isomorphism preserves how many times the global
interleaving actually peeled this branch. -/
theorem daughterPeels_eq_of_historyIso {m u : BMap} [Finite m.Dart]
    {birth slot i N : ℕ} (hi : birth+i ≤ N) {f : m.Dart → u.Dart}
    (hf : IsIso f (layerAlgorithm.explore m N) (layerAlgorithm.explore u N)) :
    daughterPeels m birth slot i = daughterPeels u birth slot i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [daughterPeels,daughterPeels, ih (by omega)]
    have hh := daughterHit_iff_of_historyIso (birth := birth) (slot := slot)
      (i := i) (by omega) hf
    change _ + (if DaughterHit layerAlgorithm m birth slot i then 1 else 0) =
      _ + (if DaughterHit layerAlgorithm u birth slot i then 1 else 0)
    rw [hh]

/-- At a pre-peel history whose selected edge hits the daughter,
the ordinary next-perimeter mass is bounded by the largest-cell
transition, with the half-perimeter read at this branch's slot. -/
theorem measure_ordinary_daughter_hit_transition_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    {ℓ birth slot i p k : ℕ} (hp : 0 < p)
    {b : List m.Dart} (hb : daughterAt A m birth slot i = some b)
    (hlen : b.length / 2 = p) (hHit : DaughterHit A m birth slot i) :
    boltzmannLaw q ℓ {u : BMap | (A.explore m (birth+i)).Same (A.explore u (birth+i)) ∧
        ((daughterAt A u birth slot (i+1)).map List.length).getD 0 / 2 = k} ≤
      cylinderMass q ℓ A m (birth+i) * P66.perimeterAtom .largest q γ p k := by
  refine (measure_mono_ae ?_).trans (P66.ordinary_largest_continuation_le hq A hp)
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu ⟨hs,hk⟩
  let : Finite u.Dart := hu
  obtain ⟨f,hf⟩ := hs
  obtain ⟨v,d,hv,hd,hdv⟩ := (daughterHit_iff_of_historyIso le_rfl hf).mp hHit
  have hmap := daughterAt_map (birth := birth) (slot := slot) (k := i) le_rfl hf
  rw [hb, Option.map_some, hv, Option.some.injEq] at hmap
  have hpv : v.length / 2 = p := by simpa [hmap] using hlen
  have hc := daughterAt_mem A u birth slot i hv
  obtain ⟨o,ho⟩ := P66.exists_orderedPeel hd hc hdv
  rw [hpv] at ho
  have he := ho.pickLargest_halfPerim hd hc hdv
  rw [daughterAt] at hk
  simp only [hv, Option.bind_some, hd, ite_eq_left hdv] at hk
  exact ⟨⟨f,hf⟩,o,ho,he.symm.trans hk⟩

private theorem daughterPeels_monotone (m : BMap) (birth slot : ℕ) :
    Monotone (daughterPeels m birth slot) :=
  monotone_nat_of_le_succ (fun i => by rw [daughterPeels]; exact Nat.le_add_right _ _)

theorem daughterHit_time_unique {m : BMap} {birth slot i i' : ℕ}
    (hi : DaughterHit layerAlgorithm m birth slot i)
    (hi' : DaughterHit layerAlgorithm m birth slot i')
    (he : daughterPeels m birth slot i = daughterPeels m birth slot i') : i = i' := by
  have H (j : ℕ) (hj : DaughterHit layerAlgorithm m birth slot j) :
      daughterPeels m birth slot (j+1) = daughterPeels m birth slot j + 1 := by
    unfold DaughterHit at hj
    rw [daughterPeels,ite_eq_left hj]
  rcases lt_trichotomy i i' with h | h | h
  · have hh := daughterPeels_monotone m birth slot (Nat.succ_le_of_lt h)
    rw [H i hi,he] at hh
    omega
  · exact h
  · have hh := daughterPeels_monotone m birth slot (Nat.succ_le_of_lt h)
    rw [H i' hi',← he] at hh
    omega

/-- Pre-peel event indexed by the number of earlier peels of the daughter
and the half-perimeter at the actual hit. -/
@[expose] def DaughterOwnHit (m : BMap) (birth slot count p n : ℕ) : Prop :=
  daughterPeels m birth slot n = count ∧ DaughterHit layerAlgorithm m birth slot n ∧
    ((daughterAt layerAlgorithm m birth slot n).map List.length).getD 0 / 2 = p

theorem DaughterOwnHit.transfer {m u : BMap} [Finite m.Dart] {birth slot count p n : ℕ}
    (h : (layerAlgorithm.explore m (birth+n)).Same (layerAlgorithm.explore u (birth+n)))
    (hs : DaughterOwnHit m birth slot count p n) :
    DaughterOwnHit u birth slot count p n := by
  obtain ⟨f,hf⟩ := h
  refine ⟨(daughterPeels_eq_of_historyIso le_rfl hf).symm.trans hs.1,
    (daughterHit_iff_of_historyIso le_rfl hf).mp hs.2.1,?_⟩
  have he := daughterAt_map (slot := slot) (birth := birth) (k := n) le_rfl hf
  obtain ⟨b,d,hb,hd,hdc⟩ := hs.2.1
  rw [hb, Option.map_some] at he
  rw [he,Option.map_some,Option.getD_some,List.length_map]
  simpa only [hb,Option.map_some,Option.getD_some] using hs.2.2

/-- The transition bound summed over the random time of the next own
peel of the daughter. A prefix condition may be included when it is
determined by the history up to that hit. -/
theorem measure_ordinary_daughter_ownHit_transition_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ birth slot count : ℕ) {p : ℕ} (hp : 0 < p) (k : ℕ) (S : Set BMap)
    (hS : ∀ {m u : BMap} [Finite m.Dart] {n : ℕ}, DaughterOwnHit m birth slot count p n →
      (layerAlgorithm.explore m (birth+n)).Same (layerAlgorithm.explore u (birth+n)) →
      (m ∈ S ↔ u ∈ S)) :
    boltzmannLaw q ℓ {u | u ∈ S ∧ ∃ n, DaughterOwnHit u birth slot count p n ∧
        ((daughterAt layerAlgorithm u birth slot (n+1)).map List.length).getD 0 / 2 = k} ≤
      boltzmannLaw q ℓ {u | u ∈ S ∧ ∃ n, DaughterOwnHit u birth slot count p n} *
        P66.perimeterAtom .largest q γ p k := by
  let A := layerAlgorithm
  let v (x : allMapClasses ℓ) := Quotient.out x.val
  let J := {a : ℕ × allMapClasses ℓ // DaughterOwnHit (v a.2) birth slot count p a.1 ∧ v a.2 ∈ S}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let C (a : J) := {u | (A.explore (v a.val.2) (birth+a.val.1)).Same
    (A.explore u (birth+a.val.1))}
  have hfin (x : allMapClasses ℓ) : Finite (v x).Dart := allMapClasses_out_finite x
  have V (u : BMap) (n : ℕ) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  refine P66.measure_le_mul_of_continuation_cover C (fun a => ?_) (fun a b => ?_) ?_ ?_ (fun a => ?_)
  · let : Finite (v a.val.2).Dart := hfin _
    obtain ⟨r,hr⟩ := exploreEvent_ball_invariant A (v a.val.2) (birth+a.val.1)
    exact (measurableSet_of_ball_invariant r hr).nullMeasurableSet
  · by_cases hd : Disjoint (C a) (C b)
    · exact Or.inr hd
    · obtain ⟨u,ha,hb⟩ := not_disjoint_iff.mp hd
      let : Finite (v a.val.2).Dart := hfin _
      let : Finite (v b.val.2).Dart := hfin _
      have ha' := a.property.1.transfer ha
      have hb' := b.property.1.transfer hb
      have he := daughterHit_time_unique ha'.2.1 hb'.2.1 (ha'.1.trans hb'.1.symm)
      obtain ⟨⟨n,x⟩,_⟩ := a
      obtain ⟨⟨n',y⟩,_⟩ := b
      change n = n' at he
      subst n'
      exact Or.inl (Set.ext fun w => ⟨
        fun hw => same_trans (V _ _) (same_trans (V _ _) hb (same_symm (V _ _) (V _ _) ha)) hw,
        fun hw => same_trans (V _ _) (same_trans (V _ _) ha (same_symm (V _ _) (V _ _) hb)) hw⟩)
  · intro a u hu
    let : Finite (v a.val.2).Dart := hfin _
    exact ⟨(hS a.property.1 hu).mp a.property.2,_,a.property.1.transfer hu⟩
  · filter_upwards [P64.ae_exists_positive_class q ℓ,
      P64.ae_finiteDart_boltzmannLaw q ℓ] with u ⟨x,_,hIso⟩ hu ⟨hSu,n,hn,_⟩
    let : Finite u.Dart := hu
    have h := explore_same_of_finiteIso A hIso (birth+n)
    have h' := same_symm (V _ _) (V _ _) h
    exact mem_iUnion.mpr ⟨⟨(n,x),hn.transfer h',(hS hn h').mp hSu⟩,h⟩
  · let n := a.val.1
    let m := v a.val.2
    let : Finite m.Dart := hfin _
    obtain ⟨b,d,hb,hd,hdb⟩ := a.property.1.2.1
    have hp' := a.property.1.2.2
    rw [hb,Option.map_some,Option.getD_some] at hp'
    have HS := measure_ordinary_daughter_hit_transition_le hq A (ℓ := ℓ) (k := k)
      hp hb hp' a.property.1.2.1
    refine (measure_mono ?_).trans HS
    intro u ⟨⟨_,i,hi,hk⟩,he⟩
    have hn := a.property.1.transfer he
    have heq := daughterHit_time_unique hi.2.1 hn.2.1 (hi.1.trans hn.1.symm)
    exact ⟨he,heq ▸ hk⟩

end GrowthFragmentationMartingales.T68W
