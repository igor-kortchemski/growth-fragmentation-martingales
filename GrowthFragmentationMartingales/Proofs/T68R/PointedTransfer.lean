/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.PointedLimit
public import GrowthFragmentationMartingales.Proofs.ExistsPositiveStable
public import GrowthFragmentationMartingales.Proofs.T68.SmallPieces
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Continuity

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open C67

private theorem eventually_pointedVolume_tail_lt {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ n in atTop, ((normalizedPointedVolume hq n : ProbabilityMeasure ℝ) : Measure ℝ)
      (Ici (B : ℝ)) < ε := by
  have ha : 1 < θ + 1 / 2 := by linarith [hq.2.2.2.1]
  obtain ⟨ρ, hρ⟩ := existsPositiveStable_proof _ ⟨one_div_pos.mpr (zero_lt_one.trans ha),
    (div_lt_one (zero_lt_one.trans ha)).mpr ha⟩
  let := hρ.1
  let F (k : ℕ) := Ici (k : ℝ)
  have he : (⋂ k, F k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt x
    exact hk.not_ge (mem_iInter.mp hx k)
  have ht := tendsto_measure_iInter_atTop (μ := ρ) (s := F)
    (fun _ => isClosed_Ici.measurableSet.nullMeasurableSet)
    (fun _ _ h => Ici_subset_Ici.mpr (by exact_mod_cast h)) ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  obtain ⟨B, hB⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨B, eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (tendsto_normalizedPointedVolume hq hρ) (F := F B) isClosed_Ici).trans_lt hB)⟩

/-- Uniform absolute continuity for the pointed laws over the unpointed
laws, on events read from the underlying maps. The conclusion also applies
to outer-probability events by taking measurable supersets. -/
theorem eventually_pointedBoltzmann_small_of_ordinary_small {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∀ E : Set BMap,
      boltzmannLaw q (n + 1) E ≤ δ →
        pointedBoltzmannLaw q (n + 1) {p | p.map ∈ E} < ENNReal.ofReal ε := by
  obtain ⟨L, _, hL, _, hweight⟩ := T68.exists_fDown_power_bounds hq
  obtain ⟨B, ht⟩ := eventually_pointedVolume_tail_lt hq (ENNReal.ofReal_pos.mpr (half_pos hε))
  let C := ((B : ℝ) + 1) * diskVolumeScale c γ θ / L
  have hC : 0 < C := div_pos (mul_pos (by positivity) (diskVolumeScale_pos hq)) hL
  let δ := ENNReal.ofReal (ε / 2 / C)
  refine ⟨δ, ENNReal.ofReal_pos.mpr (div_pos (half_pos hε) hC), ?_⟩
  filter_upwards [ht] with n hn E hE
  let μ := boltzmannLaw q (n + 1)
  let ν := pointedBoltzmannLaw q (n + 1)
  let V (m : BMap) : ℝ := Nat.card m.Vertex
  let D := diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2)
  let W := fDown q γ (n + 1)
  let S := toMeasurable μ E
  let G := {m : BMap | V m ≤ C * W}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hG : MeasurableSet G :=
    measurableSet_le ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp P64.measurable_card_vertex) measurable_const
  have hW : 0 < W := P63.fDown_pos hq (Nat.succ_pos n)
  have hD : 0 < D := mul_pos (diskVolumeScale_pos hq) (Real.rpow_pos_of_pos (by positivity) _)
  have hCW : (B : ℝ) * D ≤ C * W := by
    have hl := (hweight (n + 1) (Nat.succ_pos n)).1
    rw [Nat.cast_add, Nat.cast_one] at hl
    have he : C * (L * ((n : ℝ) + 1) ^ (θ + 1 / 2)) = ((B : ℝ) + 1) * D := by
      dsimp [C, D]
      field_simp
    calc
      _ ≤ ((B : ℝ) + 1) * D := by gcongr; linarith
      _ ≤ C * W := he ▸ mul_le_mul_of_nonneg_left hl hC.le
  have hgood : ν {p | p.map ∈ S ∩ G} ≤ ENNReal.ofReal (ε / 2) := by
    have hi := P64.lintegral_card_vertex_eq_pointed hq (Nat.succ_pos n) (hS.inter hG)
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hW).ne'
      ENNReal.ofReal_ne_top).mp
    rw [← hi, ← ENNReal.ofReal_mul hW.le, ← show C * W * (ε / 2 / C) = W * (ε / 2) by
      field_simp]
    calc
      _ ≤ ∫⁻ _ in S ∩ G, ENNReal.ofReal (C * W) ∂μ := by
        apply setLIntegral_mono' (hS.inter hG)
        intro m hm
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hm.2
      _ = ENNReal.ofReal (C * W) * μ (S ∩ G) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C * W) * δ := by
        gcongr
        exact (measure_mono inter_subset_left).trans ((measure_toMeasurable E).trans_le hE)
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hC.le hW.le)).symm
  have hbad : ν {p | p.map ∉ G} < ENNReal.ofReal (ε / 2) := by
    have hm : Measurable (fun p : PMap => V p.map / D) := fun _ _ => trivial
    change (ν.map (fun p : PMap => V p.map / D)) (Ici (B : ℝ)) < _ at hn
    rw [Measure.map_apply hm measurableSet_Ici] at hn
    refine (measure_mono fun p hp => ?_).trans_lt hn
    have hp' : C * W < V p.map := lt_of_not_ge hp
    exact (le_div_iff₀ hD).mpr (hCW.trans hp'.le)
  calc
    _ ≤ ν ({p | p.map ∈ S ∩ G} ∪ {p | p.map ∉ G}) :=
      measure_mono fun p hp => by
        by_cases hg : p.map ∈ G
        · exact Or.inl ⟨subset_toMeasurable μ E hp, hg⟩
        · exact Or.inr hg
    _ ≤ _ := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgood) hgood hbad
    _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end GrowthFragmentationMartingales.T68R
