/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.RestartLaw
public import GrowthFragmentationMartingales.Proofs.P66.OrderedPeel
public import GrowthFragmentationMartingales.Proofs.T68R.RestartBirth

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- Two successive actual filling tests give the product of the
outer history, the inner history, and the terminal restart law.
The inner-history test is chosen on the rooted filling. -/
theorem measure_ordinary_restart_twice
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A B : EdgePeelingAlgorithm) {m v : BMap} [Finite m.Dart] [Finite v.Dart]
    {ℓ : ℕ} (hm : m.perimeter = 2 * ℓ) (n s : ℕ)
    (j : Fin (A.explore m n).holes.length) (i : Fin (B.explore v s).holes.length)
    (hv : v.perimeter = 2 * ((A.explore m n).holes[j].length / 2))
    {E : Set BMap} (hE : MeasurableSet E) :
    let S := {w : BMap | (B.explore v s).Same (B.explore w s) ∧
      ∀ d, (B.explore w s).holes[i.val]? = some d → ∃ z ∈ E, IsFilling d z.toRootedMap}
    MeasurableSet S →
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
      ∀ d, (A.explore u n).holes[j.val]? = some d → ∃ w ∈ S, IsFilling d w.toRootedMap} =
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
      boltzmannLaw q ((A.explore m n).holes[j].length / 2)
        {w | (B.explore v s).Same (B.explore w s)} *
      boltzmannLaw q ((B.explore v s).holes[i].length / 2) E := by
  intro S hS
  rw [measure_ordinary_restart hq A hm n j hS]
  have H := measure_ordinary_restart hq B hv s i hE
  change boltzmannLaw q ((A.explore m n).holes[j].length / 2) S = _ at H
  rw [H, mul_assoc]

/-- At an actual largest-cycle gluing the discarded daughter's
half-perimeter is the drop minus the one glued edge. -/
theorem realized_gluing_smaller_add_one_eq_drop {A : EdgePeelingAlgorithm} {m : BMap}
    [Finite m.Dart] {i r j p a b : ℕ} {cy : List m.Dart} {d : m.Dart}
    (ho : (P66.OrderedPeel.gluing a b).Realizes A m j p)
    (hi : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy))
    (hr : r ≤ j) (hd : A.next m (A.explore m j) = some d) (hdc : d ∈ cy)
    (hfirst : ∀ t, r ≤ t → t < j → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e) :
    (min a b : ℝ) + 1 = (p : ℝ) - A.perimLargest m (i + 1) := by
  have H := ho.perimLargest_succ hi hr hd hdc hfirst
  change A.perimLargest m (i + 1) = max a b at H
  rw [H]
  have hp := ho.1
  have hsum : (min a b : ℝ) + (max a b : ℝ) = (a : ℝ) + b := by
    exact_mod_cast min_add_max a b
  rw [hp, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_max]
  linarith

/-- A matched split drop determines the normalized daughter birth
size. The correction for gluing one edge tends to zero at diverging
starting perimeter. -/
theorem tendsto_gluing_daughter_of_matched_drop {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop)
    {Y : ℕ → ℝ × ℝ≥0} {y : ℝ × ℝ≥0} (hY : Tendsto Y atTop (𝓝 y))
    {a b : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, (Y n).1 = ((min (a n) (b n) : ℝ) + 1) / ℓ n) :
    Tendsto (fun n => ((min (a n) (b n) : ℝ) / ℓ n, (Y n).2)) atTop (𝓝 y) := by
  have hvan : Tendsto (fun n => (1 : ℝ) / ℓ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓ
  have H₁ : Tendsto (fun n => (Y n).1) atTop (𝓝 y.1) :=
    continuous_fst.continuousAt.tendsto.comp hY
  have H₂ : Tendsto (fun n => (Y n).2) atTop (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp hY
  have H := (H₁.sub hvan).prodMk_nhds H₂
  rw [sub_zero, Prod.eta] at H
  refine H.congr' ?_
  filter_upwards [hs] with n hn
  simp only [hn, add_div, add_sub_cancel_right]

end GrowthFragmentationMartingales.T68R
