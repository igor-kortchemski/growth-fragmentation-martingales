/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.MarkedWatch
public import GrowthFragmentationMartingales.Proofs.P66.ContinuationCover

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- The good event on which the infinite branch has a unique infinite
frontier filling and finite side fillings at every exploration time. -/
structure InfiniteWatchGood (A : EdgePeelingAlgorithm) (ℓ : ℕ) (u : BMap) : Prop where
  approx : HasFiniteApproximants u
  perimeter : u.perimeter = 2 * ℓ
  frontier : ∀ j, ∃ c ∈ (A.explore u j).holes, (u.inside c).Infinite ∧
    ∀ b ∈ (A.explore u j).holes, b ≠ c → (u.inside b).Finite

theorem ae_infiniteWatchGood {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u ∂μ, InfiniteWatchGood A ℓ u := by
  filter_upwards [ae_hasFiniteApproximants hμ, ae_perimeter_infiniteBoltzmann hq A hℓ hμ,
    ae_infinite_hole_and_finite_sides hq A hℓ hμ] with u ha hp hf
  exact ⟨ha, hp, hf⟩

/-- The count does not depend on the bound used to form the trace on
the infinite branch. -/
theorem infiniteFrontierMark_peels_eq (A : EdgePeelingAlgorithm) {u : BMap}
    {ℓ : ℕ} (hu : InfiniteWatchGood A ℓ u) (N M s : ℕ) :
    (infiniteFrontierMark A hu.approx hu.frontier N).peels s =
      (infiniteFrontierMark A hu.approx hu.frontier M).peels s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [FrontierMark.peels, FrontierMark.peels, ih]
    rfl

/-- Each observed branch index has a first peel on the infinite support. -/
theorem infiniteWatch_attains (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {u : BMap}
    {ℓ : ℕ} (hu : InfiniteWatchGood A ℓ u) (k : ℕ) :
    ∃ j, (infiniteFrontierMark A hu.approx hu.frontier j).peels j = k ∧
      ∃ d ∈ (infiniteFrontierMark A hu.approx hu.frontier j).hole j, A.next u (A.explore u j) = some d := by
  let T (N : ℕ) := infiniteFrontierMark A hu.approx hu.frontier N
  let n (j : ℕ) := (T 0).peels j
  have hn : Monotone n := by
    apply monotone_nat_of_le_succ
    intro j
    change (T 0).peels j ≤ (T 0).peels (j + 1)
    rw [FrontierMark.peels]
    omega
  have hg (i : ℕ) : ∃ j, i ≤ n j := by
    induction i with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨j, hj, b, hb, hi, d, hdb, hd⟩ := exists_infinite_mark_peel_after A hA hu.approx hu.frontier s
      have hb' := (T j).unique j le_rfl b hb hi
      have hd' : d ∈ (T 0).hole j := hb' ▸ hdb
      refine ⟨j + 1, ?_⟩
      change i + 1 ≤ (T 0).peels (j + 1)
      rw [FrontierMark.peels, ite_eq_left ⟨d, hd', hd⟩]
      exact Nat.succ_le_succ (hs.trans (hn hj))
  let t := Nat.find (hg (k + 1))
  have ht : k + 1 ≤ n t := Nat.find_spec (hg (k + 1))
  have htpos : t ≠ 0 := by intro h; rw [h] at ht; exact (Nat.not_succ_le_zero _ ht)
  let s := t - 1
  have hts : t = s + 1 := by dsimp [s]; omega
  have hlt : n s < k + 1 := by
    by_contra! h
    have hh := Nat.find_min' (hg (k + 1)) h
    change t ≤ s at hh
    omega
  rw [hts] at ht
  change k + 1 ≤ (T 0).peels (s + 1) at ht
  rw [FrontierMark.peels] at ht
  by_cases hh : ∃ d ∈ (T 0).hole s, A.next u (A.explore u s) = some d
  · rw [ite_eq_left hh] at ht
    refine ⟨s, ?_, hh⟩
    rw [infiniteFrontierMark_peels_eq A hu s 0]
    change n s = k
    change k + 1 ≤ n s + 1 at ht
    omega
  · rw [ite_eq_right hh] at ht
    exact (not_le_of_gt hlt (by simpa only [Nat.add_zero] using ht)).elim

/-- Two infinite completions in the same terminal marked cylinder have
the same branch count and observed perimeter prefix through that mark. -/
theorem infiniteWatch_agreement {A : EdgePeelingAlgorithm} {ℓ j : ℕ}
    {m : BMap} [Finite m.Dart] (a : Fin (A.explore m j).holes.length)
    {u v : BMap} (hu : InfiniteWatchGood A ℓ u) (hv : InfiniteWatchGood A ℓ v)
    (hU : u ∈ infiniteMarkedCylinder A j a) (hV : v ∈ infiniteMarkedCylinder A j a) :
    let U := infiniteFrontierMark A hu.approx hu.frontier j
    let V := infiniteFrontierMark A hv.approx hv.frontier j
    U.peels j = V.peels j ∧
      (∀ k ≤ U.peels j, A.perimInf u k = A.perimInf v k) ∧
      ((∃ d ∈ U.hole j, A.next u (A.explore u j) = some d) ↔
       (∃ d ∈ V.hole j, A.next v (A.explore v j) = some d)) := by
  let U := infiniteFrontierMark A hu.approx hu.frontier j
  let V := infiniteFrontierMark A hv.approx hv.frontier j
  obtain ⟨f, hf⟩ := hU.1
  obtain ⟨f', hf'⟩ := hV.1
  obtain ⟨g, H, hg⟩ := exists_peelHistoryMap_of_common_reference A hf hf'
  let b := (A.explore m j).holes[a]
  have hb : b ∈ (A.explore m j).holes := List.getElem_mem a.isLt
  have mark (w : BMap) {f₀ : m.Dart → w.Dart} (hf₀ : IsIso f₀ (A.explore m j) (A.explore w j))
      (hw : InfiniteWatchGood A ℓ w) (hm : w ∈ infiniteMarkedCylinder A j a) :
      b.map (across f₀) = (infiniteFrontierMark A hw.approx hw.frontier j).hole j := by
    have hh : (A.explore w j).holes[a.val]? = some (b.map (across f₀)) := by
      rw [hf₀.holes, List.getElem?_map, List.getElem?_eq_getElem a.isLt, Option.map_some]
      rfl
    exact (infiniteFrontierMark A hw.approx hw.frontier j).unique j le_rfl _ (List.mem_of_getElem? hh) (hm.2 _ hh)
  have he : (U.hole j).map g = V.hole j := by
    rw [← mark u hf hu hU, ← mark v hf' hv hV]
    exact hg j le_rfl b hb
  refine ⟨U.peels_eq_of_terminal H V he le_rfl,
    fun k hk => U.perimeter_prefix_eq_of_terminal H V he hk, ?_⟩
  have hnext := H.next j le_rfl
  constructor
  · rintro ⟨d, hd, hn⟩
    exact ⟨g d, he ▸ List.mem_map_of_mem hd, by rw [hnext, hn, Option.map_some]⟩
  · rintro ⟨b, hb, hn⟩
    rw [hnext] at hn
    cases hd : A.next u (A.explore u j) with
    | none => simp [hd] at hn
    | some d =>
      have he' : g d = b := by simpa only [hd, Option.map_some, Option.some.injEq] using hn
      exact ⟨d, (H.mem_map_iff le_rfl hd (U.mem j le_rfl)).mp (he.symm ▸ he'.symm ▸ hb), rfl⟩

/-- The time of the first peel of the cycle at observed index `k`. -/
def InfiniteWatchAt (A : EdgePeelingAlgorithm) (ℓ k j : ℕ) (u : BMap) : Prop :=
  ∃ h : InfiniteWatchGood A ℓ u, let T := infiniteFrontierMark A h.approx h.frontier j
    T.peels j = k ∧ ∃ d ∈ T.hole j, A.next u (A.explore u j) = some d

/-- Countable identifiers of finite histories with a specified terminal
infinite hole. -/
abbrev InfiniteWatchIndex (A : EdgePeelingAlgorithm) (ℓ : ℕ) :=
  Σ j : ℕ, Σ x : allMapClasses ℓ, Fin (A.explore (Quotient.out x.val) j).holes.length

noncomputable def InfiniteWatchIndex.cylinder {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (a : InfiniteWatchIndex A ℓ) : Set BMap :=
  infiniteMarkedCylinder A a.1 a.2.2

theorem infiniteWatchIndex_countable (A : EdgePeelingAlgorithm) (ℓ : ℕ) :
    Countable (InfiniteWatchIndex A ℓ) := by
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  infer_instance

/-- The stopped history cylinders cover every observed index on the
infinite support. -/
theorem exists_infiniteWatchIndex (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {ℓ k : ℕ} {u : BMap} (hu : InfiniteWatchGood A ℓ u) :
    ∃ a : InfiniteWatchIndex A ℓ, u ∈ a.cylinder ∧ InfiniteWatchAt A ℓ k a.1 u := by
  obtain ⟨j, hj, hd⟩ := infiniteWatch_attains A hA hu k
  obtain ⟨x, hx⟩ := exists_perimeter_class_explore_same A u hu.approx hu.perimeter j
  let T := infiniteFrontierMark A hu.approx hu.frontier j
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp (T.mem j le_rfl)
  let a' : Fin (A.explore (Quotient.out x.val) j).holes.length :=
    ⟨a.val, (same_hole_count hx).symm ▸ a.isLt⟩
  have he : (A.explore u j).holes[a'.val]? = some (T.hole j) :=
    (List.getElem?_eq_getElem a.isLt).trans (congrArg some ha)
  refine ⟨⟨j, x, a'⟩, ⟨hx, ?_⟩, hu, hj, hd⟩
  intro b hb
  exact Option.some.inj (he.symm.trans hb) ▸ T.marked _ le_rfl

/-- The witness's first watch time and preceding perimeter prefix are
constant on the good portion of its marked history cylinder. -/
theorem InfiniteWatchAt.transport {A : EdgePeelingAlgorithm} {ℓ k : ℕ}
    {a : InfiniteWatchIndex A ℓ} {u v : BMap} (hu : u ∈ a.cylinder) (hv : v ∈ a.cylinder)
    (hU : InfiniteWatchAt A ℓ k a.1 u) (hV : InfiniteWatchGood A ℓ v) :
    InfiniteWatchAt A ℓ k a.1 v ∧ ∀ i ≤ k, A.perimInf u i = A.perimInf v i := by
  obtain ⟨hU, hc, hd⟩ := hU
  let : Finite (Quotient.out a.2.1.val).Dart := allMapClasses_out_finite _
  obtain ⟨he, hp, hn⟩ := infiniteWatch_agreement a.2.2 hU hV hu hv
  exact ⟨⟨hV, he.symm.trans hc, hn.mp hd⟩, fun i hi => hp i (hc.symm ▸ hi)⟩

theorem InfiniteWatchAt.time_eq {A : EdgePeelingAlgorithm} {ℓ k j j' : ℕ} {u : BMap}
    (h : InfiniteWatchAt A ℓ k j u) (h' : InfiniteWatchAt A ℓ k j' u) : j = j' := by
  obtain ⟨hu, hk, d, hd, hn⟩ := h
  obtain ⟨hu', hk', d', hd', hn'⟩ := h'
  let T := infiniteFrontierMark A hu.approx hu.frontier j
  let T' := infiniteFrontierMark A hu'.approx hu'.frontier j'
  obtain ⟨r, hr, hs, hf⟩ := T.distSeq_at (s := j) le_rfl
  obtain ⟨r', hr', hs', hf'⟩ := T'.distSeq_at (s := j') le_rfl
  rw [hk] at hs
  rw [hk'] at hs'
  obtain ⟨hrr, hcc⟩ := Prod.mk.inj (hs.symm.trans hs')
  have hcc' := Option.some.inj hcc
  apply le_antisymm
  · by_contra! hlt
    exact hf j' (hrr ▸ hr') hlt d' (hcc' ▸ hd') hn'
  · by_contra! hlt
    exact hf' j (hrr.symm ▸ hr) hlt d (hcc'.symm ▸ hd) hn

/-- Each observed infinite perimeter is measurable up to a null set. -/
theorem aemeasurable_perimInf {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (k : ℕ) :
    AEMeasurable (fun u => A.perimInf u k) μ := by
  let : Countable (InfiniteWatchIndex A ℓ) := infiniteWatchIndex_countable A ℓ
  apply aemeasurable_to_countable' fun z => ?_
  let J := {a : InfiniteWatchIndex A ℓ // ∃ u ∈ a.cylinder,
    InfiniteWatchAt A ℓ k a.1 u ∧ A.perimInf u k = z}
  have hm (a : J) : NullMeasurableSet a.val.cylinder μ := by
    let x := a.val.2.1
    let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
    obtain ⟨v, hv⟩ := mem_iUnion.mp x.property
    have hp := (P61.mapClass_out_constraints (⟨x.val, hv⟩ : mapClasses ℓ v)).2.1
    exact nullMeasurableSet_infiniteMarkedCylinder A a.val.1 hq hp hμ a.val.2.2
  refine (NullMeasurableSet.iUnion hm).congr ?_
  filter_upwards [ae_infiniteWatchGood hq A hℓ hμ] with u hu
  apply propext
  constructor
  · intro hm
    obtain ⟨a, ha⟩ := mem_iUnion.mp hm
    obtain ⟨v, hv, hV, hz⟩ := a.property
    exact ((hV.transport hv ha hu).2 k le_rfl).symm.trans hz
  · intro hz
    obtain ⟨a, ha, hU⟩ := exists_infiniteWatchIndex A hA hu (k := k)
    exact mem_iUnion.mpr ⟨⟨a, u, ha, hU, hz⟩, ha⟩

/-- The good portion of a marked history cylinder. -/
def InfiniteWatchIndex.goodCylinder {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (a : InfiniteWatchIndex A ℓ) : Set BMap :=
  a.cylinder ∩ {u | InfiniteWatchGood A ℓ u}

/-- Two good cylinders at the same time that share a completion agree
on both the ordered history and the location of the infinite filling. -/
theorem InfiniteWatchIndex.goodCylinder_eq {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    {a b : InfiniteWatchIndex A ℓ} {u : BMap} (ha : u ∈ a.goodCylinder)
    (hb : u ∈ b.goodCylinder) (ht : a.1 = b.1) :
    a.goodCylinder = b.goodCylinder := by
  obtain ⟨j, x, i⟩ := a
  obtain ⟨j', y, i'⟩ := b
  change j = j' at ht
  subst j'
  have ha₁ := ha.1.1
  have hb₁ := hb.1.1
  let vx := valid_of_edgeReachable (perimeter_pos (Quotient.out x.val))
    (explore_reachable A (Quotient.out x.val) j)
  let vy := valid_of_edgeReachable (perimeter_pos (Quotient.out y.val))
    (explore_reachable A (Quotient.out y.val) j)
  let vu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u j)
  have he : i.val = i'.val := by
    let T := infiniteFrontierMark A ha.2.approx ha.2.frontier j
    let c := matchingHole A j ha₁ i
    let c' := matchingHole A j hb₁ i'
    have h₁ := matchingHole_lookup A j ha₁ i
    have h₂ := matchingHole_lookup A j hb₁ i'
    have hc := T.unique j le_rfl c (matchingHole_mem A j ha₁ i) (ha.1.2 _ h₁)
    have hc' := T.unique j le_rfl c' (matchingHole_mem A j hb₁ i') (hb.1.2 _ h₂)
    have hf := (List.pairwise_iff_getElem.mp (T.frontier j le_rfl).holes_disjoint)
    have hne : c ≠ [] := vu.nonempty _ (matchingHole_mem A j ha₁ i)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c hne
    have hval {r : Fin (A.explore (Quotient.out x.val) j).holes.length} :
        r.val < (A.explore u j).holes.length := (same_hole_count ha₁) ▸ r.isLt
    have hval' : i'.val < (A.explore u j).holes.length := (same_hole_count hb₁) ▸ i'.isLt
    have hgi : (A.explore u j).holes[i.val]'(hval (r := i)) = c := rfl
    have hgi' : (A.explore u j).holes[i'.val]'hval' = c' := rfl
    rcases lt_trichotomy i.val i'.val with hl | he | hr
    · exact (List.disjoint_left.mp (hf _ _ (hval (r := i)) hval' hl)
        (hgi.symm ▸ hd) (hgi'.symm ▸ hc'.symm ▸ hc ▸ hd)).elim
    · exact he
    · exact (List.disjoint_left.mp (hf _ _ hval' (hval (r := i)) hr)
        (hgi'.symm ▸ hc'.symm ▸ hc ▸ hd) (hgi.symm ▸ hd)).elim
  have hs₁ := same_trans vy hb₁ (same_symm vx vu ha₁)
  have hs₂ := same_trans vx ha₁ (same_symm vy vu hb₁)
  ext w
  constructor
  · intro hw
    exact ⟨⟨same_trans vy hs₁ hw.1.1, fun c hc => hw.1.2 c (he.symm ▸ hc)⟩, hw.2⟩
  · intro hw
    exact ⟨⟨same_trans vx hs₂ hw.1.1, fun c hc => hw.1.2 c (he ▸ hc)⟩, hw.2⟩

/-- After a one-step bound is proved inside each old marked history
cylinder, the countable continuation cover yields the perimeter-prefix
bound under the infinite Boltzmann law. -/
theorem perimInf_prefix_le_of_cylinder_le
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) (k : ℕ) (x : ℕ → ℕ) (y : ℕ)
    (hLocal : ∀ (a : InfiniteWatchIndex A ℓ) (u : BMap), u ∈ a.cylinder →
      InfiniteWatchAt A ℓ k a.1 u → A.perimInf u k = x k →
        μ (a.goodCylinder ∩ {v | A.perimInf v (k + 1) = y}) ≤
          μ a.goodCylinder * perimeterAtom .infinite q γ (x k) y) :
    μ {u | (∀ i ≤ k, A.perimInf u i = x i) ∧ A.perimInf u (k + 1) = y} ≤
      μ {u | ∀ i ≤ k, A.perimInf u i = x i} * perimeterAtom .infinite q γ (x k) y := by
  let H := {u | ∀ i ≤ k, A.perimInf u i = x i}
  let B := {u | u ∈ H ∧ A.perimInf u (k + 1) = y}
  let J := {a : InfiniteWatchIndex A ℓ // ∃ u ∈ a.cylinder, InfiniteWatchAt A ℓ k a.1 u ∧ u ∈ H}
  let C (a : J) := a.val.goodCylinder
  let : Countable (InfiniteWatchIndex A ℓ) := infiniteWatchIndex_countable A ℓ
  have hgood := ae_infiniteWatchGood hq A hℓ hμ
  have hm (a : J) : NullMeasurableSet (C a) μ := by
    let x := a.val.2.1
    let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
    obtain ⟨v, hv⟩ := mem_iUnion.mp x.property
    have hp := (P61.mapClass_out_constraints (⟨x.val, hv⟩ : mapClasses ℓ v)).2.1
    exact (nullMeasurableSet_infiniteMarkedCylinder A a.val.1 hq hp hμ a.val.2.2).congr
      (hgood.mono fun _ h => propext ⟨fun hc => ⟨hc, h⟩, And.left⟩)
  have ht (a : J) {u : BMap} (hu : u ∈ C a) : InfiniteWatchAt A ℓ k a.val.1 u ∧ u ∈ H := by
    obtain ⟨v, hv, hV, hVH⟩ := a.property
    obtain ⟨hU, he⟩ := hV.transport hv hu.1 hu.2
    exact ⟨hU, fun i hi => (he i hi).symm.trans (hVH i hi)⟩
  change μ B ≤ μ H * _
  refine measure_le_mul_of_continuation_cover C hm ?_ (fun a _ hu => (ht a hu).2) ?_ ?_
  · intro a b
    by_cases h : Disjoint (C a) (C b)
    · exact Or.inr h
    · obtain ⟨u, ha, hb⟩ := not_disjoint_iff.mp h
      exact Or.inl (InfiniteWatchIndex.goodCylinder_eq ha hb ((ht a ha).1.time_eq (ht b hb).1))
  · filter_upwards [hgood] with u hu hB
    obtain ⟨a, ha, hU⟩ := exists_infiniteWatchIndex A hA hu (k := k)
    exact mem_iUnion.mpr ⟨⟨a, u, ha, hU, hB.1⟩, ha, hu⟩
  · intro a
    obtain ⟨u, hu, hU, hH⟩ := a.property
    exact (measure_mono (fun _ hv => ⟨hv.2, hv.1.2⟩ :
      B ∩ C a ⊆ C a ∩ {v | A.perimInf v (k + 1) = y})).trans
        (hLocal a.val u hu hU (hH k le_rfl))

/-- At the next full exploration step after the watch time, the
two infinite marks record the two observed perimeters and the new mark
belongs to the peeled hole's daughters. -/
theorem InfiniteWatchAt.successor {A : EdgePeelingAlgorithm} {ℓ k j : ℕ} {u : BMap}
    (h : InfiniteWatchAt A ℓ k j u) :
    ∃ (d : u.Dart) (b c : List u.Dart),
      b ∈ (A.explore u j).holes ∧ c ∈ (A.explore u (j + 1)).holes ∧
      (u.inside b).Infinite ∧ (u.inside c).Infinite ∧
      A.next u (A.explore u j) = some d ∧ d ∈ b ∧
      c ∈ peelHole (A.explore u j).faces d (after d b) ∧
      b.length / 2 = A.perimInf u k ∧ c.length / 2 = A.perimInf u (k + 1) := by
  obtain ⟨hu, hk, d, hd, hn⟩ := h
  let T := infiniteFrontierMark A hu.approx hu.frontier (j + 1)
  have he : T.peels j = k := (infiniteFrontierMark_peels_eq A hu (j + 1) j j).trans hk
  have he' : T.peels (j + 1) = k + 1 := by rw [FrontierMark.peels, he, ite_eq_left ⟨d, hd, hn⟩]
  have hmem := T.child_after_hit le_rfl hd hn
  obtain ⟨r, _, hr, _⟩ := T.distSeq_at (s := j) (Nat.le_succ j)
  obtain ⟨s, _, hs, _⟩ := T.distSeq_at (s := j + 1) le_rfl
  rw [he] at hr
  rw [he'] at hs
  refine ⟨d, T.hole j, T.hole (j + 1), T.mem _ (Nat.le_succ j), T.mem _ le_rfl,
    T.marked _ (Nat.le_succ j), T.marked _ le_rfl, hn, hd, hmem, ?_, ?_⟩
  · unfold EdgePeelingAlgorithm.perimInf EdgePeelingAlgorithm.distHalfPerim
    unfold EdgePeelingAlgorithm.pickInfinite
    rw [hr]
    rfl
  · unfold EdgePeelingAlgorithm.perimInf EdgePeelingAlgorithm.distHalfPerim
    unfold EdgePeelingAlgorithm.pickInfinite
    rw [hs]
    rfl

/-- The inferred infinite chain law on a measurable version, conditional
on the single-history continuation estimate. -/
theorem exists_isChain_perimInf_of_cylinder_le
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (hLocal : ∀ (a : InfiniteWatchIndex A ℓ) (k y : ℕ) (u : BMap), u ∈ a.cylinder →
      InfiniteWatchAt A ℓ k a.1 u →
        μ (a.goodCylinder ∩ {v | A.perimInf v (k + 1) = y}) ≤
          μ a.goodCylinder * perimeterAtom .infinite q γ (A.perimInf u k) y) :
    ∃ P : ℕ → BMap → ℕ, (∀ᵐ u ∂μ, ∀ k, P k u = A.perimInf u k) ∧
      SelfSimilarMarkovChains.IsChain (perimeterKernel hq .infinite) (Nat.succPNat ℓ)
        (fun k u => Nat.succPNat (P k u)) μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let h (k : ℕ) := aemeasurable_perimInf hq A hA hℓ hμ k
  let P (k : ℕ) := (h k).mk (fun u => A.perimInf u k)
  have he : ∀ᵐ u ∂μ, ∀ k, P k u = A.perimInf u k :=
    ae_all_iff.mpr fun k => (h k).ae_eq_mk.symm
  refine ⟨P, he, isChain_of_prefix_le (fun k =>
    (measurable_of_countable Nat.succPNat).comp (h k).measurable_mk) ?_ ?_⟩
  · filter_upwards [he, ae_perimeter_infiniteBoltzmann hq A hℓ hμ] with u hu hp
    rw [hu]
    change Nat.succPNat (A.distHalfPerim u _ 0) = _
    rw [distHalfPerim_zero, hp]
    congr 1
    omega
  · intro k x y
    have hstate (k : ℕ) (n : ℕ+) : Nat.succPNat k = n ↔ k = (n : ℕ) - 1 := by
      have hn := n.pos
      constructor
      · intro he'
        have hcast : k + 1 = (n : ℕ) := congrArg Subtype.val he'
        omega
      · intro he'
        apply Subtype.ext
        change k + 1 = (n : ℕ)
        omega
    simp only [hstate, perimeterKernel_apply, shiftedPerimeterAtom]
    have hprefix :
        {u : BMap | ∀ r ≤ k, P r u = (x r : ℕ) - 1} =ᵐ[μ]
          {u | ∀ r ≤ k, A.perimInf u r = (x r : ℕ) - 1} := by
      filter_upwards [he] with u hu
      simp only [hu]
    have hlast :
        {u : BMap | (∀ r ≤ k, P r u = (x r : ℕ) - 1) ∧ P (k + 1) u = (y : ℕ) - 1} =ᵐ[μ]
          {u | (∀ r ≤ k, A.perimInf u r = (x r : ℕ) - 1) ∧
            A.perimInf u (k + 1) = (y : ℕ) - 1} := by
      filter_upwards [he] with u hu
      simp only [hu]
    rw [measure_congr hprefix, measure_congr hlast]
    apply perimInf_prefix_le_of_cylinder_le hq A hA hℓ hμ
    intro a u ha hu hp
    rw [← hp]
    exact hLocal a k _ u ha hu

end GrowthFragmentationMartingales.P66
