/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.ReassembledReadback

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21
open N6

/-- On a tilted tree, all the observations agree almost surely with their
joint measurable version. -/
theorem ae_taggedData_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x q : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ q P)
    {A : ℝ × (Ω × (ℕ → ℕ)) → TaggedData}
    (hAe : ∀ z w ℓ, (∀ n, birthTime α z (ξ w) (ζ w) (leafAncestor ℓ n) ≠ ⊤) →
      A (z, w, ℓ) = taggedData α z ξ ζ (w, ℓ)) :
    ∀ᵐ p ∂P, A (x, p) = taggedData α x ξ ζ p := by
  filter_upwards [ae_leafAncestor_birthTime_ne_top h hP] with p hp
  exact hAe x p.1 p.2 hp

/-- The measured segment sequence and side observations transfer jointly
between realizations of the tilted law. -/
theorem lintegral_taggedData_eq_of_isTiltedLaw {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    {α x q : ℝ} {P : Measure (Ω × (ℕ → ℕ))} {P' : Measure (Ω' × (ℕ → ℕ))}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    (hP : IsTiltedLaw α x ξ ζ μ q P) (hP' : IsTiltedLaw α x ξ' ζ' μ' q P')
    {F : TaggedData → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (taggedData α x ξ ζ p) ∂P) =
      ∫⁻ p, F (taggedData α x ξ' ζ' p) ∂P' := by
  obtain ⟨B, hB, hBe⟩ := exists_taggedSegment_observation α
  choose D hD hDe using fun l : ℕ × ℕ => exists_sideFamily_observation α l.1 l.2
  let W (p : TaggedCells) : TaggedData := (B p, fun l => D l p)
  have hW : Measurable W := hB.prodMk (Measurable.of_eval hD)
  have hWe (z : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (ℓ : ℕ → ℕ)
      (hy : ∀ u, IsCadlag (y u)) (hf : ∀ n, birthTime α z y l (leafAncestor ℓ n) ≠ ⊤) :
      W (cell α z y l, ℓ) = taggedData α z (fun _ : Unit => y) (fun _ => l) ((), ℓ) :=
    Prod.ext (hBe z y l ℓ hy) (funext fun k => hDe k z y l ℓ hy (hf (k.1 + 1)))
  calc
    _ = ∫⁻ p, (F ∘ W) (observe α x ξ ζ p) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_leafAncestor_birthTime_ne_top h hP] with p hp
      exact congrArg F (hWe x (ξ p.1) (ζ p.1) p.2 (fun u => (h.isDriver u).cadlag _) hp).symm
    _ = ∫⁻ p, (F ∘ W) (observe α x ξ' ζ' p) ∂P' := by
      rw [← lintegral_map (hF.comp hW) (measurable_observe h α x),
        map_taggedCells_eq_of_isCellDriving hx hq hneg h h' hP hP',
        lintegral_map (hF.comp hW) (measurable_observe h' α x)]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_leafAncestor_birthTime_ne_top h' hP'] with p hp
      exact congrArg F (hWe x (ξ' p.1) (ζ' p.1) p.2 (fun u => (h'.isDriver u).cadlag _) hp)

/-- Default the mass in a continuation test only when the segment has
zero birth weight. -/
@[expose] noncomputable def continuationMass (s : TagSegment) : PositiveMass :=
  open Classical in ⟨if 0 < s.2 then s.2 else 1, by split_ifs with h; exacts [h, one_pos]⟩

theorem measurable_continuationMass : Measurable continuationMass := by
  classical
  exact (measurable_snd.ite (measurableSet_lt measurable_const measurable_snd)
    measurable_const).subtype_mk

theorem continuationMass_val {s : TagSegment} (hs : 0 < s.2) :
    (continuationMass s).1 = s.2 := by simp only [continuationMass, hs, ite_true]

/-- The first side labels have a measurable version at every realized
first daughter, without a requirement on later daughters. -/
theorem exists_rootSide_observation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α x : ℝ) :
    ∃ R : Ω → ℕ → ℕ → SideDatum, (∀ j r, Measurable (fun w => R w j r)) ∧
      ∀ w j r, negJumpTime (motherPath α x (N6.drivingArray h w [])) j ≠ ⊤ →
        R w j r = (taggedData α x ξ ζ (w, fun _ => j)).2 (0, r) := by
  choose D hD hDe using fun r => exists_sideFamily_observation α 0 r
  let R (w : Ω) (j r : ℕ) := D r (cell α x (ξ w) (ζ w), fun _ => j)
  have hc : Measurable (fun w => cell α x (ξ w) (ζ w)) :=
    (measurable_cellArray_param h α).comp (measurable_const.prodMk measurable_id)
  refine ⟨R, fun j r => (hD r).comp (hc.prodMk measurable_const), ?_⟩
  intro w j r ht
  apply hDe r x (ξ w) (ζ w) (fun _ => j) (fun u => (h.isDriver u).cadlag w)
  change 0 + negJumpTime (motherPath α x (N6.drivingArray h w [])) j ≠ ⊤
  rwa [zero_add]

/-- Finiteness of every chosen birth in the daughter suffices for finiteness
of every chosen birth in the reassembled tree. -/
theorem birthTime_reassembled_ne_top {E : Type*} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {α x : ℝ} (j : ℕ) (d : E) (D : ℕ → Ulam → E) (p : TaggedTree E)
    (hj : negJumpTime (cellProcess α x (ξ d) (ζ d)) j ≠ ⊤)
    (hp : ∀ n, birthTime α (negJumpSize (cellProcess α x (ξ d) (ζ d)) j)
      (fun u => ξ (p.1 u)) (fun u => ζ (p.1 u)) (leafAncestor p.2 n) ≠ ⊤) :
    ∀ n, birthTime α x (fun u => ξ ((reassembleTaggedTree j (d, D, p)).1 u))
      (fun u => ζ ((reassembleTaggedTree j (d, D, p)).1 u))
      (leafAncestor (reassembleTaggedTree j (d, D, p)).2 n) ≠ ⊤ := by
  let W := (reassembleTaggedTree j (d, D, p)).1
  have hw (u : Ulam) : W (u ++ [j]) = p.1 u := by
    classical
    change assembleTreeSamples d (fun k => if k = j then p.1 else D k) (u ++ [j]) = _
    simp only [assembleTreeSamples_append, ite_true]
  intro n
  cases n with
  | zero => exact ENNReal.zero_ne_top
  | succ n =>
    change birthTime α x (fun u => ξ (W u)) (fun u => ζ (W u))
      (leafAncestor (prependTag j p.2) (n + 1)) ≠ ⊤
    rw [leafAncestor_prependTag, N6.birthTime_subtree, ENNReal.add_ne_top]
    constructor
    · change 0 + negJumpTime (cellProcess α x (ξ d) (ζ d)) j ≠ ⊤
      rwa [zero_add]
    · simp_rw [hw]
      exact hp n

end GrowthFragmentationMartingales.N21
