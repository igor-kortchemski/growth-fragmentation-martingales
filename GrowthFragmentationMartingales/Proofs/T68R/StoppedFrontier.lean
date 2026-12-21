/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Resume
public import GrowthFragmentationMartingales.Proofs.T68R.FrozenMass
public import GrowthFragmentationMartingales.Proofs.T68.CutoffRestart

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- The first halt of an exploration. -/
@[expose] def FirstHalt (A : EdgePeelingAlgorithm) (m : BMap) (k : ℕ) : Prop :=
  A.next m (A.explore m k) = none ∧ ∀ j < k, A.next m (A.explore m j) ≠ none

theorem firstHalt_unique {A : EdgePeelingAlgorithm} {m : BMap} {k n : ℕ}
    (hk : FirstHalt A m k) (hn : FirstHalt A m n) : k = n := by
  rcases lt_trichotomy k n with h | h | h
  · exact (hn.2 _ h hk.1).elim
  · exact h
  · exact (hk.2 _ h hn.1).elim

/-- The resumed-history fibres corresponding to first halts of the cutoff
exploration. These are measurable events of the resumed exploration. -/
def cutoffHaltFibre (cutoff ℓ k : ℕ) : Set BMap :=
  ⋃ x : {x : allMapClasses ℓ //
      FirstHalt (cutoffLayerAlgorithm cutoff) (Quotient.out x.val) k},
    InfBoltzmann.historyEvent (resumeAt (cutoffLayerAlgorithm cutoff) k) k x.val

private theorem resumeAt_prefix_same_of_fibre {A : EdgePeelingAlgorithm} {m u : BMap} [Finite m.Dart]
    {k : ℕ} (h : ((resumeAt A k).explore m k).Same ((resumeAt A k).explore u k)) :
    (A.explore m k).Same (A.explore u k) ∧ (resumeAt A k).explore u k = A.explore u k := by
  obtain ⟨f, hf⟩ := h
  have H (j : ℕ) (hj : j ≤ k) :
      (resumeAt A k).explore u j = A.explore u j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < k := by omega
      obtain hf' := finite_history_prefix_iso (resumeAt A k) hj'.le hf
      have hcl := gluedDartCount_eq_of_iso (explore_reachable (resumeAt A k) m j) hf'
      rw [resumeAt_explore_prefix A m hj'.le] at hcl
      have hlt : gluedDartCount ((resumeAt A k).explore u j) < 2 * k := by
        have hle := gluedDartCount_explore_le A m j
        omega
      rw [EdgePeelingAlgorithm.explore, EdgePeelingAlgorithm.explore]
      change (match (if gluedDartCount ((resumeAt A k).explore u j) < 2 * k then
            A.next u ((resumeAt A k).explore u j) else
            layerAlgorithm.next u ((resumeAt A k).explore u j)) with
          | some d => edgePeel ((resumeAt A k).explore u j) d
          | none => (resumeAt A k).explore u j) = _
      rw [ite_eq_left hlt, ih hj'.le]
      rfl
  refine ⟨⟨f, ?_⟩, H k le_rfl⟩
  rwa [resumeAt_explore_prefix A m le_rfl, H k le_rfl] at hf

theorem cutoffHaltFibre_firstHalt {cutoff ℓ k : ℕ} {u : BMap}
    (hu : u ∈ cutoffHaltFibre cutoff ℓ k) :
    FirstHalt (cutoffLayerAlgorithm cutoff) u k ∧
      (resumeAt (cutoffLayerAlgorithm cutoff) k).explore u k =
        (cutoffLayerAlgorithm cutoff).explore u k := by
  obtain ⟨x, hx⟩ := mem_iUnion.mp hu
  let : Finite (Quotient.out x.val.val).Dart := allMapClasses_out_finite x.val
  obtain ⟨hh, he⟩ := resumeAt_prefix_same_of_fibre hx
  exact ⟨(first_halt_iff_of_same hh).mp x.property, he⟩

theorem measurableSet_cutoffHaltFibre (cutoff ℓ k : ℕ) :
    MeasurableSet[(resumeAt (cutoffLayerAlgorithm cutoff) k).filtration k]
      (cutoffHaltFibre cutoff ℓ k) := by
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  refine ⟨MeasurableSet.iUnion (fun x => InfBoltzmann.measurableSet_history _ _ _
    ⟨_, mem_range_self x.val⟩), ?_⟩
  intro u v huv
  let A := resumeAt (cutoffLayerAlgorithm cutoff) k
  let V (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w k)
  have he := huv k le_rfl
  simp only [cutoffHaltFibre, mem_iUnion]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, same_trans (V (Quotient.out x.val.val)) hx he⟩,
    fun ⟨x, hx⟩ => ⟨x, same_trans (V (Quotient.out x.val.val)) hx (same_symm (V u) (V v) he)⟩⟩

theorem disjoint_cutoffHaltFibre (cutoff ℓ : ℕ) :
    Pairwise (fun i j => Disjoint (cutoffHaltFibre cutoff ℓ i) (cutoffHaltFibre cutoff ℓ j)) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
    hij (firstHalt_unique (cutoffHaltFibre_firstHalt hi).1 (cutoffHaltFibre_firstHalt hj).1)

theorem ae_mem_cutoffHaltFibre (q : ℕ → NNReal) (ℓ cutoff : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, ∃ k, m ∈ cutoffHaltFibre cutoff ℓ k := by
  filter_upwards [P64.ae_exists_positive_class q ℓ, P64.ae_finiteDart_boltzmannLaw q ℓ]
    with m ⟨x, _, hxm⟩ hm
  let : Finite m.Dart := hm
  let C := cutoffLayerAlgorithm cutoff
  let u := Quotient.out x.val
  let : Finite u.Dart := allMapClasses_out_finite x
  obtain ⟨n, hn, _⟩ := cutoffLayerAlgorithm_stops m cutoff
  have hex : ∃ k, C.next m (C.explore m k) = none := ⟨n, hn⟩
  let k := Nat.find hex
  have hk : FirstHalt C m k := ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hC := explore_same_of_finiteIso C hxm k
  refine ⟨k, mem_iUnion.mpr ⟨⟨x, (first_halt_iff_of_same hC).mpr hk⟩, ?_⟩⟩
  exact explore_same_of_finiteIso (resumeAt C k) hxm k

/-- A comparison with the actual resumed cutoff explorations implies a
uniform bound for the summed discarded power. The stopping fibres and
their measurability follow from the construction of the switch. -/
theorem exists_cutoff_resumed_power_tail_bound {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ cutoff : ℕ,
      ∀ (R : BMap → ℕ → ℝ) (ε : ℝ), 0 < ε →
      (∀ᵐ m ∂boltzmannLaw q ℓ, ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ r, ∃ j, (ℓ : ℝ) ^ (θ + 3 / 2) * R m r ≤
          (resumeAt (cutoffLayerAlgorithm cutoff) k).cycleMart q γ (k + j) m) →
      boltzmannLaw q ℓ {m | ∃ r, ε ≤ R m r} ≤ ENNReal.ofReal (C * cutoff / ℓ / ε) := by
  obtain ⟨C, hC, h⟩ := exists_frozenDescendant_power_tail_le hq
  refine ⟨C, hC, fun {ℓ} hℓ cutoff R ε hε hR => ?_⟩
  refine h hℓ cutoff (fun k => resumeAt (cutoffLayerAlgorithm cutoff) k)
    (cutoffHaltFibre cutoff ℓ) (measurableSet_cutoffHaltFibre cutoff ℓ)
    (disjoint_cutoffHaltFibre cutoff ℓ) ?_ R ε hε ?_
  · intro k m hm
    obtain ⟨hhalt, he⟩ := cutoffHaltFibre_firstHalt hm
    rw [he]
    exact (cutoffLayerAlgorithm_none_iff
      (explore_reachable (cutoffLayerAlgorithm cutoff) m k) cutoff).mp hhalt.1
  · filter_upwards [hR, ae_mem_cutoffHaltFibre q ℓ cutoff] with m hm ⟨k, hk⟩ r
    exact ⟨k, hk, hm k (cutoffHaltFibre_firstHalt hk).1 r⟩

end GrowthFragmentationMartingales.T68R
