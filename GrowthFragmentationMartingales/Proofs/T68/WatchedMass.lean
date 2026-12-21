/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchedCylinder
public import GrowthFragmentationMartingales.Proofs.T68.MarkAncestry

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

/-- On the relative window the marked history cylinder lies in the watched
singleton fibre almost surely. Its mass gives the endpoint lower bound
required for the transfer. -/
theorem watched_prefix_core_mass {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {anchor : ℕ} (h0 : 0 < anchor)
    (n : ℕ) (P : ℕ → ℕ) (word : ℕ → OrientedStep) (hP : P 0 = anchor)
    (hw : ∀ i ≤ n, 3 * anchor ≤ 4 * P i ∧ 4 * P i ≤ 5 * anchor)
    (hinc : ∀ i < n, (P (i + 1) : ℤ) = P i + (word i).increment) :
    let A := largestLayerAlgorithm
    let R := ∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ)
    (∀ μ : Measure BMap, IsInfiniteBoltzmann q anchor μ →
      ∃ S : Set BMap, NullMeasurableSet S μ ∧
        S ⊆ {u | orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) n =
          fun i => some (word i.val)} ∧
        μ S = R * ENNReal.ofReal (hUp (P n) / hUp anchor)) ∧
    R * ENNReal.ofReal (hDown (P n) / hDown anchor) ≤ pointedBoltzmannLaw q anchor
      {p | orientedPrefix A p.map (EdgePeelingAlgorithm.pickPointed p.map.toRootedMap p.pt) n =
        fun i => some (word i.val)} := by
  dsimp only
  let A := largestLayerAlgorithm
  let E := geometricWordEvent A anchor n P word
  obtain ⟨j, hslot, hInf, hPt⟩ := measure_markedGeometricWordEvent hq hθ h0 n P word hP hw hinc
  constructor
  · intro μ hμ
    obtain ⟨v, hfin, hp, hv, _⟩ := exists_realized_word h0 n P word hP hw hinc
    let : Finite v.Dart := hfin
    have hEq := geometricWordEvent_eq_cylinder A P word hp hv
    let T : Set BMap := {u | u ∈ E ∧
      ∀ b, (A.explore u n).holes[j]? = some b → (u.toRootedMap.inside b).Infinite}
    let F : Set BMap := {u | orientedPrefix A u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap) n =
      fun i => some (word i.val)}
    have hvE : v ∈ E := ⟨hp, hv⟩
    obtain ⟨b, hb, _, _⟩ := hslot v hvE
    let k : Fin (A.explore v n).holes.length := ⟨j, List.getElem?_eq_some_iff.mp hb |>.choose⟩
    have hT : T = infiniteMarkedCylinder A n k := by
      ext u
      change (u ∈ E ∧ ∀ b, (A.explore u n).holes[j]? = some b →
          (u.toRootedMap.inside b).Infinite) ↔
        (A.explore v n).Same (A.explore u n) ∧
          ∀ b, (A.explore u n).holes[j]? = some b → (u.toRootedMap.inside b).Infinite
      rw [show E = _ from hEq]
      rfl
    have hnull : NullMeasurableSet T μ :=
      hT.symm ▸ nullMeasurableSet_infiniteMarkedCylinder A n hq hp hμ k
    have hsub : T ≤ᵐ[μ] F := by
      filter_upwards [ae_unique_infinite_hole A n hq hp hμ] with u hu
      rintro ⟨he, hmark⟩
      obtain ⟨b, hb, hlen, _⟩ := hslot u he
      have hi := hmark b hb
      have hmem := List.mem_of_getElem? hb
      have he' : (A.explore v n).Same (A.explore u n) := by
        exact (Set.ext_iff.mp hEq u).mp he
      exact (geometricWordEvent_watched_of_terminal h0 P word hP hw hinc he
        (fun z => (u.toRootedMap.inside z).Infinite)
        (fun i _ => exists_infinite_hole_of_terminal A u i hi) hmem hlen
        (fun a ha him => hu he' a ha him b hmem hi)).2
    have hAe : T ∩ F =ᵐ[μ] T := hsub.mono (fun _ hu => propext ⟨And.left, fun hu' => ⟨hu', hu hu'⟩⟩)
    exact ⟨T ∩ F, hnull.congr hAe.symm, inter_subset_right, (measure_congr hAe).trans (hInf μ hμ)⟩
  · rw [← hPt]
    apply measure_mono_ae
    filter_upwards [ae_pointedBoltzmann_finiteDart q anchor] with p hp
    rintro ⟨he, hmark⟩
    let : Finite p.map.Dart := hp
    obtain ⟨b, hb, hlen, _⟩ := hslot p.map he
    have hm := hmark b hb
    have hmem := List.mem_of_getElem? hb
    exact (geometricWordEvent_watched_of_terminal h0 P word hP hw hinc he
      (fun z => p.pt ∈ fillingVertices z)
      (fun _ hi => exists_pointed_hole_of_terminal A p hi hmem hm) hmem hlen
      (fun a ha ha' => pointed_hole_unique A p n ha hmem ha' hm)).2

end GrowthFragmentationMartingales.T68
