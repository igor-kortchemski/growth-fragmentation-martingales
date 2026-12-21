/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.ReassembledTilt
public import GrowthFragmentationMartingales.Proofs.T42.RootSideReadback
public import GrowthFragmentationMartingales.Proofs.T42.DaughterReadback
public import GrowthFragmentationMartingales.Proofs.T42.ParametricSideObservation

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

abbrev SideDatum := (ℝ≥0 → Measure ℝ) × ℝ
abbrev TaggedData := (ℕ → TagSegment) × ((ℕ × ℕ) → SideDatum)

/-- Data needed for testing the tagged path and a finite set of P7 labels. -/
@[expose] noncomputable def taggedData {A : Type*} (α x : ℝ)
    (ξ : A → Ulam → Path) (ζ : A → Ulam → ℝ≥0∞) (p : A × (ℕ → ℕ)) : TaggedData :=
  (taggedSegment α x (ξ p.1) (ζ p.1) p.2, fun l =>
    (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2,
      labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2))

/-- The noninitial observations, with the generation origin shifted by one. -/
@[expose] def tailTaggedData (p : TaggedData) : TaggedData :=
  (fun n => p.1 (n + 1), fun l => p.2 (l.1 + 1, l.2))

theorem measurable_tailTaggedData : Measurable tailTaggedData :=
  (Measurable.of_eval fun n => (measurable_pi_apply (n + 1)).comp measurable_fst).prodMk
    (Measurable.of_eval fun l => (measurable_pi_apply (l.1 + 1, l.2)).comp measurable_snd)

/-- A positive birth weight determines a realized, positive-mass daughter. -/
theorem daughterBirthWeight_live {α q x : ℝ} (d : KilledDriver) {j : ℕ}
    (h : N20.daughterBirthWeight α q x d j ≠ 0) :
    0 < (birthSegment α x d j).2 ∧ negJumpTime (motherPath α x d) j ≠ ⊤ := by
  constructor
  · by_contra hn
    apply h
    change ¬0 < negJumpSize (cellProcess α x d.1.1 d.2) j at hn
    simp only [N20.daughterBirthWeight, N20.birthWeight, hn, ite_false]
  · exact fun ht => h (daughterBirthWeight_eq_zero_of_negJumpTime_eq_top d ht)

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ)

local notation "Y" => (fun (W : Ulam → E) u => ξ (W u))
local notation "L" => (fun (W : Ulam → E) u => ζ (W u))
local notation "dₖ" => (fun d => ((N4.driverPath hξ d, ζ d) : KilledDriver))

theorem taggedData_head_reassembled {α x : ℝ} (j : ℕ) (d : E) (D : ℕ → Ulam → E)
    (p : TaggedTree E) :
    (taggedData α x Y L (reassembleTaggedTree j (d, D, p))).1 0 =
      birthSegment α x (dₖ d) j := rfl

/-- All observations after reassembly's first switch are those in the
inserted subtree. -/
theorem taggedData_tail_reassembled {α x : ℝ} (j : ℕ) (d : E) (D : ℕ → Ulam → E)
    (p : TaggedTree E) (hbirth : negJumpTime (motherPath α x (dₖ d)) j ≠ ⊤)
    (hp : ∀ n, birthTime α (birthSegment α x (dₖ d) j).2 (Y p.1) (L p.1)
      (leafAncestor p.2 n) ≠ ⊤) :
    tailTaggedData (taggedData α x Y L (reassembleTaggedTree j (d, D, p))) =
      taggedData α (birthSegment α x (dₖ d) j).2 Y L p := by
  classical
  let W := (reassembleTaggedTree j (d, D, p)).1
  let z := (birthSegment α x (dₖ d) j).2
  have hw (u : Ulam) : W (u ++ [j]) = p.1 u := by
    change assembleTreeSamples d (fun k => if k = j then p.1 else D k) (u ++ [j]) = _
    simp only [assembleTreeSamples_append, ite_true]
  have hY : (fun u => Y W (u ++ [j])) = Y p.1 := funext fun u => congrArg ξ (hw u)
  have hL : (fun u => L W (u ++ [j])) = L p.1 := funext fun u => congrArg ζ (hw u)
  have hz : initialSize α x (Y W) (L W) [j] = z := rfl
  have hb : birthTime α x (Y W) (L W) [j] ≠ ⊤ := by
    change 0 + negJumpTime (motherPath α x (dₖ d)) j ≠ ⊤
    rwa [zero_add]
  apply Prod.ext
  · funext n
    change taggedSegment α x (Y W) (L W) (prependTag j p.2) (n + 1) = _
    rw [taggedSegment_prependTag, hz, hY, hL]
    rfl
  · funext l
    have hh := hp (l.1 + 1)
    change birthTime α z (Y p.1) (L p.1) (leafAncestor p.2 (l.1 + 1)) ≠ ⊤ at hh
    rw [← hY, ← hL, ← hz] at hh
    apply Prod.ext
    · change sideFamily α x (Y W) (L W) (prependTag j p.2) (l.1 + 1) l.2 = _
      rw [sideFamily_prependTag j p.2 l.1 l.2 hb hh, hz, hY, hL]
      rfl
    · change labelJumpSize α x (Y W) (L W) (prependTag j p.2) (l.1 + 1) l.2 = _
      rw [labelJumpSize_prependTag, hz, hY, hL]
      rfl

/-- The first P7 observations of the reassembled tree are exactly those
of the original root and ordinary daughter arrays. -/
theorem taggedData_firstSide_reassembled {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (j : ℕ) (d : E)
    (D : ℕ → Ulam → E) (p : TaggedTree E)
    (hbirth : negJumpTime (motherPath α x (dₖ d)) j ≠ ⊤)
    (hfin : jumpPowerSum (motherPath α x (dₖ d)) q ⊤ ≠ ⊤) (r : ℕ) :
    (taggedData α x Y L (reassembleTaggedTree j (d, D, p))).2 (0, r) =
      (taggedData α x Y L (assembleTreeSamples d D, fun _ => j)).2 (0, r) := by
  classical
  let D' (k : ℕ) := if k = j then p.1 else D k
  let K (W : Ulam → E) (u : Ulam) : KilledDriver := dₖ (W u)
  obtain ⟨n, ⟨hcut, ht⟩, _⟩ := existsUnique_firstLiveJump_of_rank hx e he (dₖ d) hbirth
  have hroot : K (assembleTreeSamples d D') [] = K (assembleTreeSamples d D) [] := rfl
  have hrows (k : ℕ) (hk : k ≠ j) (u : Ulam) :
      K (assembleTreeSamples d D') (u ++ [k]) = K (assembleTreeSamples d D) (u ++ [k]) := by
    simp only [K, assembleTreeSamples_append, D', hk, ite_false]
  have h := rootSide_eq_of_agree_off_tag hx hq (K (assembleTreeSamples d D)) (e n)
    hroot hrows ht.symm hcut.2 hfin p.2 (fun _ => j) r
  exact h

end GrowthFragmentationMartingales.N21
