/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.HeightDensity
public import GrowthFragmentationMartingales.Proofs.P66.WatchTransport

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- All frozen-ancestry tags are determined by the exploration history.
The transport preserves their order, including where split daughters
have equal lengths. -/
theorem frozenAncestry_map_of_history_iso {m u : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (cutoff : ℕ) {n : ℕ} {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m n) (A.explore u n)) :
    ∀ j ≤ n, frozenAncestry A u cutoff j =
      (frozenAncestry A m cutoff j).map (fun c => (c.1.map (across f), c.2)) := by
  let g := across f
  intro j hj
  induction j with
  | zero =>
    have H := (finite_history_prefix_iso A (Nat.zero_le n) hf).holes
    have H' : u.boundary = m.boundary.map g := by
      simpa only [EdgePeelingAlgorithm.explore, WithHoles.start, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] using H
    simp only [frozenAncestry, List.map_cons, List.map_nil, H', List.length_map, g]
  | succ j ih =>
    have hj' : j ≤ n := (Nat.le_succ j).trans hj
    have hprefix := finite_history_prefix_iso A hj' hf
    let e := A.explore m j
    let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m j)
    have hnext := A.next_eq m u _ _ f (explore_reachable A m j) (explore_reachable A u j) hprefix
    cases hd : A.next m (A.explore m j) with
    | none => simp only [frozenAncestry, hd, hnext, Option.map_none, ih hj']
    | some d =>
      have hnext' : A.next u (A.explore u j) = some (g d) := by
        simpa only [hd, Option.map_some] using hnext
      obtain ⟨parent, hparent, hdparent⟩ := A.mem_hole m e d hd
      simp only [frozenAncestry, hd, hnext', ih hj', List.flatMap_map, List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨c, mark⟩ hc
      have hcm : c ∈ e.holes := by
        rw [← frozenAncestry_map_fst A m cutoff j]
        exact List.mem_map_of_mem hc
      have hmem : g d ∈ c.map g ↔ d ∈ c := by
        constructor
        · intro H
          obtain ⟨a, ha, heq⟩ := List.mem_map.mp H
          have H' : a = d := m.edge.injective (hprefix.bijOn.injOn
            (F.right_side c hcm a ha) (F.right_side parent hparent d hdparent) (u.edge.injective heq))
          exact H' ▸ ha
        · exact List.mem_map_of_mem
      by_cases hdc : d ∈ c
      · rw [ite_eq_left hdc, ite_eq_left (hmem.mpr hdc),
          P66.peelHole_map_of_history_iso A hj hf hcm hdc hd]
        simp only [List.map_map, Function.comp_def, List.length_map]
      · have hb : g d ∉ c.map (across f) := hmem.not.mpr hdc
        simp only [ite_eq_right hdc, ite_eq_right hb, List.map_cons, List.map_nil]

/-- At the first settled history, erase the cycles whose ancestry has
already entered the cutoff. -/
noncomputable def frozenRankAt (p : ℝ) (ℓ cutoff r : ℕ) (m : BMap) : EllDec p :=
  if h : ∃ n, FirstSettled m r n then
    let H := frozenAncestry layerAlgorithm m cutoff (Nat.find h)
    rankFamily p fun i : Fin H.length => if H[i].2 then 0 else (H[i].1.length : ℝ) / 2 / ℓ
  else 0

theorem frozenRankAt_of_no_firstSettled {m : BMap} {r : ℕ}
    (hn : ¬ ∃ n, FirstSettled m r n) (p : ℝ) (ℓ cutoff : ℕ) :
    frozenRankAt p ℓ cutoff r m = 0 := by
  rw [frozenRankAt, dite_eq_right hn]

theorem frozenRankAt_of_firstSettled {m : BMap} {r n : ℕ} (hn : FirstSettled m r n)
    (p : ℝ) (ℓ cutoff : ℕ) :
    frozenRankAt p ℓ cutoff r m =
      let H := frozenAncestry layerAlgorithm m cutoff n
      rankFamily p fun i : Fin H.length => if H[i].2 then 0 else (H[i].1.length : ℝ) / 2 / ℓ := by
  let h : ∃ j, FirstSettled m r j := ⟨n, hn⟩
  rw [frozenRankAt, dite_eq_left h]
  exact congrArg (fun j =>
    let H := frozenAncestry layerAlgorithm m cutoff j
    rankFamily p fun i : Fin H.length => if H[i].2 then 0 else (H[i].1.length : ℝ) / 2 / ℓ)
    (firstSettled_unique (Nat.find_spec h) hn)

/-- The erased ranking is invariant under the settled history. -/
theorem frozenRankAt_eq_of_same {m u : BMap} [Finite m.Dart] {r n : ℕ}
    (hn : FirstSettled m r n)
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
    (p : ℝ) (ℓ cutoff : ℕ) :
    frozenRankAt p ℓ cutoff r m = frozenRankAt p ℓ cutoff r u := by
  rw [frozenRankAt_of_firstSettled hn, frozenRankAt_of_firstSettled ((firstSettled_iff_of_same h).mp hn)]
  obtain ⟨f, hf⟩ := h
  let H := frozenAncestry layerAlgorithm m cutoff n
  let J := frozenAncestry layerAlgorithm u cutoff n
  have he : J = H.map (fun c => (c.1.map (across f), c.2)) :=
    frozenAncestry_map_of_history_iso layerAlgorithm cutoff hf n le_rfl
  let g : Fin H.length ≃ Fin J.length := finCongr (by rw [he, List.length_map])
  change (rankFamily p fun i : Fin H.length => if H[i].2 then 0 else (H[i].1.length : ℝ) / 2 / ℓ) =
    (rankFamily p fun i : Fin J.length => if J[i].2 then 0 else (J[i].1.length : ℝ) / 2 / ℓ)
  rw [← rankFamily_reindex g]
  congr 1
  funext i
  have hi : (g i).val = i.val := rfl
  have ho : J[(g i).val]? = some (H[i.val].1.map (across f), H[i.val].2) := by
    rw [hi, he, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some]
  rw [List.getElem?_eq_getElem (g i).isLt] at ho
  have hval := Option.some.inj ho
  change (if H[i.val].2 then 0 else (H[i.val].1.length : ℝ) / 2 / ℓ) =
    (if J[(g i).val].2 then 0 else (J[(g i).val].1.length : ℝ) / 2 / ℓ)
  rw [hval]
  simp only [List.length_map]


/-- Every frozen-ancestry readout below the settled height is
determined by that history. -/
theorem SettledHistory.frozenRankAt_eq {ℓ r s : ℕ} (a : SettledHistory ℓ r)
    {m u : BMap} (hma : m ∈ a.event) (hua : u ∈ a.event) (hs : s ≤ r)
    (p : ℝ) (cutoff : ℕ) :
    frozenRankAt p ℓ cutoff s m = frozenRankAt p ℓ cutoff s u := by
  let v : BMap := Quotient.out a.representative.val
  let : Finite v.Dart := allMapClasses_out_finite _
  let n := a.val.1
  have hva : v ∈ a.event := a.event_eq ▸
    (show v ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from
      same_refl (layerAlgorithm.explore v n))
  have hs' : LayerSettled s (layerAlgorithm.explore v n) :=
    fun c hc d hd => (WithTop.coe_le_coe.mpr hs).trans ((a.property v hva).1 c hc d hd)
  have hb : ∃ j, LayerSettled s (layerAlgorithm.explore v j) := ⟨n, hs'⟩
  let k := Nat.find hb
  have hk : FirstSettled v s k := ⟨Nat.find_spec hb, fun j hj => Nat.find_min hb hj⟩
  have hkn : k ≤ n := Nat.find_min' hb hs'
  have H (w : BMap) (hw : w ∈ a.event) :
      frozenRankAt p ℓ cutoff s v = frozenRankAt p ℓ cutoff s w := by
    obtain ⟨f, hf⟩ : (layerAlgorithm.explore v n).Same (layerAlgorithm.explore w n) :=
      show w ∈ InfBoltzmann.historyEvent layerAlgorithm n a.representative from a.event_eq.symm ▸ hw
    exact frozenRankAt_eq_of_same hk ⟨f, finite_history_prefix_iso layerAlgorithm hkn hf⟩ p ℓ cutoff
  exact (H m hma).symm.trans (H u hua)

/-- The ranked path obtained by discarding frozen ancestry at an integer cutoff. -/
@[expose] noncomputable def frozenRankedBallPathAt (θ : ℝ) (cutoff ℓ : ℕ) (m : BMap) (t : ℝ≥0) :
    EllDec (θ + 3 / 2) :=
  frozenRankAt (θ + 3 / 2) ℓ cutoff ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ m

/-- The ranked path with frozen ancestry at cutoff `ℓ / (k + 1)`. -/
@[expose] noncomputable def frozenRankedBallPath (θ : ℝ) (k ℓ : ℕ) :=
  frozenRankedBallPathAt θ (ℓ / (k + 1)) ℓ

/-- The uniform ranked error event for frozen ancestry is a union of
first-settled histories on the approximant support. -/
theorem exists_settledHistory_frozen_rank_error_at (θ : ℝ) (cutoff ℓ : ℕ)
    {T T' : ℝ≥0} (hT : T ≤ T') (η : ℝ) :
    let r := ⌊(ℓ : ℝ) ^ (θ - 1) * T'⌋₊
    ∃ J : Set (SettledHistory ℓ r), ∀ μ : Measure BMap,
      (∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) →
      {m | ∃ t ≤ T, η < dist (frozenRankedBallPathAt θ cutoff ℓ m t) (rankedBallPath θ ℓ m t)}
        =ᵐ[μ] ⋃ a : J, a.val.event := by
  intro r
  let E := {m | ∃ t ≤ T, η < dist (frozenRankedBallPathAt θ cutoff ℓ m t) (rankedBallPath θ ℓ m t)}
  let J := {a : SettledHistory ℓ r | Quotient.out a.representative.val ∈ E}
  refine ⟨J, fun μ hm => hm.mono fun m ⟨hm, hp⟩ => ?_⟩
  obtain ⟨a, ha⟩ := exists_mem_settledHistory hm hp r
  have H (b : SettledHistory ℓ r) (hb : m ∈ b.event) :
      Quotient.out b.representative.val ∈ E ↔ m ∈ E := by
    let u : BMap := Quotient.out b.representative.val
    let : Finite u.Dart := allMapClasses_out_finite _
    have hu : u ∈ b.event := b.event_eq ▸
      (show u ∈ InfBoltzmann.historyEvent layerAlgorithm b.val.1 b.representative from
        same_refl (layerAlgorithm.explore u b.val.1))
    have he (t : ℝ≥0) (ht : t ≤ T) :
        dist (frozenRankedBallPathAt θ cutoff ℓ u t) (rankedBallPath θ ℓ u t) =
          dist (frozenRankedBallPathAt θ cutoff ℓ m t) (rankedBallPath θ ℓ m t) := by
      let s := ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊
      have hs : s ≤ r := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr (ht.trans hT)) (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _))
      unfold frozenRankedBallPathAt rankedBallPath
      rw [b.frozenRankAt_eq hu hb hs, b.rank_dualBall_eq (finite_hasFiniteApproximants u) hm hu hb hs]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, (he t ht) ▸ h⟩,
      fun ⟨t, ht, h⟩ => ⟨t, ht, (he t ht).symm ▸ h⟩⟩
  apply propext
  change m ∈ E ↔ m ∈ ⋃ a : J, a.val.event
  constructor
  · intro hm
    exact mem_iUnion.mpr ⟨⟨a, (H a ha).mpr hm⟩, ha⟩
  · intro h
    obtain ⟨b, hb⟩ := mem_iUnion.mp h
    exact (H b.val hb).mp b.property

/-- The settled history representation at reciprocal cutoffs. -/
theorem exists_settledHistory_frozen_rank_error (θ : ℝ) (k ℓ : ℕ)
    {T T' : ℝ≥0} (hT : T ≤ T') (η : ℝ) :
    let r := ⌊(ℓ : ℝ) ^ (θ - 1) * T'⌋₊
    ∃ J : Set (SettledHistory ℓ r), ∀ μ : Measure BMap,
      (∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) →
      {m | ∃ t ≤ T, η < dist (frozenRankedBallPath θ k ℓ m t) (rankedBallPath θ ℓ m t)}
        =ᵐ[μ] ⋃ a : J, a.val.event :=
  exists_settledHistory_frozen_rank_error_at θ (ℓ / (k + 1)) ℓ hT η

end GrowthFragmentationMartingales.T68R
