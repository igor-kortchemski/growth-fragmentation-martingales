/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CellHandoffSwitch
public import Mathlib.MeasureTheory.Function.Floor

public section

open Function Set MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21

/-- The selected leaf can make its first switch at only one representative
of a live root jump. -/
theorem pairwiseDisjoint_taggedRootCutEvent
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (e : ℕ → JumpCutIndex) : Pairwise (Disjoint on taggedRootCutEvent hξ α x e) := by
  intro i j hij
  refine disjoint_left.2 fun p hi hj => hij ?_
  let d : KilledDriver := (N4.driverPath hξ (p.1 []), ζ (p.1 []))
  let J (k : ℕ) := jumpCut (e k) d.1.1
  have hi' : firstLiveJump e i d := hi.1
  have hj' : firstLiveJump e j d := hj.1
  have ha : switchAge α x (jumpCutHistory (e i) d.1) =
      switchAge α x (jumpCutHistory (e j) d.1) :=
    ENNReal.coe_inj.mp (hi.2.symm.trans hj.2)
  rw [switchAge_jumpCutHistory, switchAge_jumpCutHistory] at ha
  have ht : (J i).toNNReal = (J j).toNNReal := (eventTime_strictMono d.1.2 hx).injective ha
  have he : J i = J j :=
    (ENNReal.coe_toNNReal (ne_top_of_lt hi'.2)).symm.trans
      ((congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) ht).trans (ENNReal.coe_toNNReal (ne_top_of_lt hj'.2)))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hj'.1 ⟨i,hij⟩ he).elim
  · exact hij
  · exact (hi'.1 ⟨j,hij⟩ he.symm).elim

/-- Read the live tagged handoff by its per-cylinder code and a rational
activation-date interval. The absent code covers the other first events. -/
theorem exists_measurable_rawHandoff_partition
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray)
    {α x b : ℝ} (hx : 0 < x) (hb : 0 < b) (e : ℕ → JumpCutIndex) {δ : ℚ} (hδ : 0 < δ) :
    let H (n : ℕ) (p : TaggedTree E) := (taggedRootCutData hξ α hx D₀ (e n) p).1.1
    let S (n : ℕ) := taggedRootCutEvent hξ α x e n ∩ {p | FirstRawTagHandoff x b (H n p).1 (H n p).2.1}
    let grid (n : ℕ) (p : TaggedTree E) := ⌊(switchAge α x (H n p) : ℝ) / (δ : ℝ)⌋₊
    ∃ C : TaggedTree E → Unit ⊕ (ℕ × ℕ), Measurable C ∧
      (∀ p n j, C p = .inr (n,j) ↔ p ∈ S n ∧ grid n p = j) ∧
      (∀ p, C p = .inl () ↔ ∀ n, p ∉ S n) ∧
      ∀ p n j, C p = .inr (n,j) →
        (switchAge α x (H n p) : ℝ) ∈ Ico ((j : ℝ) * δ) ((j + 1 : ℝ) * δ) := by
  intro H S grid
  have hδr : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hH (n : ℕ) : Measurable (H n) := (measurable_taggedRootCutData hξ α hx D₀ (e n)).fst.fst
  have hS (n : ℕ) : MeasurableSet (S n) := (measurableSet_taggedRootCutEvent hξ α x e n).inter
    (hH n (measurableSet_firstRawTagHandoff x hb))
  have hg (n : ℕ) : Measurable (grid n) :=
    ((measurable_coe_nnreal_real.comp ((measurable_switchAge α x).comp (hH n))).div_const _).nat_floor
  let T (k : ℕ × ℕ) := S k.1 ∩ (grid k.1) ⁻¹' {k.2}
  have hT (k : ℕ × ℕ) : MeasurableSet (T k) := (hS k.1).inter (hg k.1 (measurableSet_singleton k.2))
  have hu : (⋃ k, T k) = ⋃ n, S n := by
    ext p
    simp only [mem_iUnion]
    exact ⟨fun ⟨k,hk⟩ => ⟨k.1,hk.1⟩, fun ⟨n,hn⟩ => ⟨(n,grid n p),hn,rfl⟩⟩
  have hdis : Pairwise (Disjoint on T) := by
    intro k l hkl
    refine disjoint_left.2 fun p hk hl => hkl ?_
    have he : k.1 = l.1 := by
      by_contra hn
      exact disjoint_left.1 (pairwiseDisjoint_taggedRootCutEvent hξ hx e hn) hk.1.1 hl.1.1
    exact Prod.ext he ((mem_singleton_iff.mp hk.2).symm.trans (he ▸ mem_singleton_iff.mp hl.2))
  obtain ⟨F,hF,hFspec⟩ := exists_measurable_piecewise T hT
    (fun k (_ : TaggedTree E) => (Sum.inr k : Unit ⊕ (ℕ × ℕ))) (fun _ => measurable_const)
    (fun _ _ hkl _ hp => (disjoint_left.1 (hdis hkl) hp.1 hp.2).elim)
  let C := (⋃ k, T k).piecewise F (fun _ => Sum.inl ())
  have hC : Measurable C := hF.piecewise (.iUnion hT) measurable_const
  have hc (p : TaggedTree E) (n j : ℕ) : C p = .inr (n,j) ↔ p ∈ T (n,j) := by
    constructor
    · intro he
      by_cases hp : p ∈ ⋃ k, T k
      · obtain ⟨k,hk⟩ := mem_iUnion.1 hp
        have hcp : C p = Sum.inr k := (piecewise_eq_of_mem _ _ _ hp).trans (hFspec k hk)
        simpa only [Sum.inr.inj (hcp.symm.trans he)] using hk
      · have hcp : C p = Sum.inl () := piecewise_eq_of_notMem _ _ _ hp
        exact (Sum.inl_ne_inr (hcp.symm.trans he)).elim
    · intro hp
      exact (piecewise_eq_of_mem _ _ _ (mem_iUnion.2 ⟨(n,j),hp⟩)).trans (hFspec (n,j) hp)
  refine ⟨C,hC,hc,?_,?_⟩
  · intro p
    constructor
    · intro he n hn
      have hh := (hc p n (grid n p)).2 ⟨hn,rfl⟩
      exact Sum.inl_ne_inr (he.symm.trans hh)
    · intro he
      apply piecewise_eq_of_notMem
      rw [hu]
      exact fun hp => let ⟨n,hn⟩ := mem_iUnion.1 hp; he n hn
  · intro p n j he
    have hj : grid n p = j := ((hc p n j).1 he).2
    let t := (switchAge α x (H n p) : ℝ)
    have ht : 0 ≤ t / (δ : ℝ) := div_nonneg (NNReal.coe_nonneg _) hδr.le
    have h₁ := Nat.floor_le ht
    have h₂ := Nat.lt_floor_add_one (t / (δ : ℝ))
    change (⌊t / (δ : ℝ)⌋₊ : ℝ) ≤ t / (δ : ℝ) at h₁
    change t / (δ : ℝ) < (⌊t / (δ : ℝ)⌋₊ : ℝ) + 1 at h₂
    change ⌊t / (δ : ℝ)⌋₊ = j at hj
    rw [hj] at h₁ h₂
    exact ⟨(le_div_iff₀ hδr).1 h₁, (div_lt_iff₀ hδr).1 h₂⟩

end GrowthFragmentationMartingales.T68W
