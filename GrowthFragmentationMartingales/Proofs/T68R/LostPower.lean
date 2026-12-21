/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ResumeComparison
public import GrowthFragmentationMartingales.Proofs.T68R.StoppedFrontier
public import GrowthFragmentationMartingales.Proofs.T68R.PointedTransfer

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A ball cycle lies in a stopped hole when all its darts are on the
boundary of that hole, have their opposites there, or face its interior. -/
def InCutHole {m : BMap} (e : WithHoles m.toRootedMap) (D : Set m.Dart) : Prop :=
  ∃ c ∈ e.holes, ∀ d ∈ D, d ∈ c ∨ m.edge d ∈ c ∨ m.leftFace d ∈ m.inside c

/-- A single stopped hole containing every dart gives geometric discard. -/
theorem inCutHole_intro {m : BMap} {e : WithHoles m.toRootedMap} {D : Set m.Dart}
    {c : List m.Dart} (hc : c ∈ e.holes)
    (hD : ∀ d ∈ D, d ∈ c ∨ m.edge d ∈ c ∨ m.leftFace d ∈ m.inside c) :
    InCutHole e D := ⟨c, hc, hD⟩

theorem not_glued_of_inCutHole {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (F : Frontier e) {D : Set m.Dart} (hD : InCutHole e D) {d : m.Dart} (hd : d ∈ D) :
    ¬ IsGlued e d := by
  obtain ⟨c, hc, h⟩ := hD
  intro hg
  rcases h d hd with hd | hd | hd
  · exact hg.2.1 (List.mem_flatten.mpr ⟨c, hc, hd⟩)
  · exact hg.2.2 (List.mem_flatten.mpr ⟨c, hc, hd⟩)
  · exact Set.disjoint_left.mp (F.inside_disjoint_faces hc) hg.1 hd

/-- The selected cycles in cut holes inject into a single resumed
frontier at this radius. The same index works for the sum over all
selected cycles. -/
theorem exists_resumeAt_cycle_injection (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    {k : ℕ} (hk : ∀ i < k, A.next m (A.explore m i) ≠ none)
    (hpath : ∀ a ∈ (A.explore m k).sides,
      ExploredPath (A.explore m k) (faceHeight m.toRootedMap (m.leftFace a)) a) (r : ℕ) :
    ∃ j, let J := (resumeAt A k).explore m (k + j)
         ∃ f : {D : dualBallCycles m.toRootedMap r // InCutHole (A.explore m k) D.val} →
             Fin J.holes.length,
           Function.Injective f ∧ ∀ D, D.val.val.ncard = J.holes[(f D).val].length := by
  obtain ⟨j, hball, _, hnew, hhigh⟩ := exists_resumeAt_level A m hk hpath r
  let J := (resumeAt A k).explore m (k + j)
  let F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m k)
  let V := frontier_of_reachable (perimeter_pos m) (explore_reachable (resumeAt A k) m (k + j))
  let I := {D : dualBallCycles m.toRootedMap r // InCutHole (A.explore m k) D.val}
  have hw (D : I) : ∃ i : Fin J.holes.length, D.val.val = {a | a ∈ J.holes[i.val]} := by
    obtain ⟨c, hc, he⟩ := resumed_level_contains_cycle
      (explore_reachable (resumeAt A k) m (k + j)) hball hnew hhigh D.val
        (fun _ hd => not_glued_of_inCutHole F D.property hd)
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hc
    exact ⟨⟨i, hi⟩, hget ▸ he⟩
  choose f hf using hw
  refine ⟨j, f, ?_, ?_⟩
  · intro a b hab
    have H := hf a
    rw [hab, ← hf b] at H
    exact Subtype.ext (Subtype.ext H)
  · intro D
    rw [hf D, show {a | a ∈ J.holes[(f D).val]} =
      (J.holes[(f D).val].toFinset : Set m.Dart) by ext; simp, Set.ncard_coe_finset]
    exact List.toFinset_card_of_nodup
      ((List.nodup_flatten.mp V.nodup).1 _ (List.getElem_mem (f D).isLt))

/-- The lost mass inside the halted cutoff holes, summed over all
dual-ball cycles at a single radius. -/
noncomputable def cutHolePower (θ : ℝ) (ℓ : ℕ) {m : BMap}
    (e : WithHoles m.toRootedMap) (r : ℕ) : ℝ :=
  ∑' D : {D : dualBallCycles m.toRootedMap r // InCutHole e D.val},
    ((D.val.val.ncard : ℝ) / 2 / ℓ) ^ (θ + 3 / 2)

/-- The normalized summed mass is bounded by the cycle martingale of
the resumed exploration at a common peeling index. -/
theorem exists_resumeAt_cycleMart_ge_cutHolePower {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
      {k : ℕ}, (∀ i < k, A.next m (A.explore m i) ≠ none) →
      (∀ d ∈ (A.explore m k).sides,
        ExploredPath (A.explore m k) (faceHeight m.toRootedMap (m.leftFace d)) d) →
      ∀ {ℓ : ℕ}, 0 < ℓ → ∀ r, ∃ j,
        (ℓ : ℝ) ^ (θ + 3 / 2) * (a * cutHolePower θ ℓ (A.explore m k) r) ≤
          (resumeAt A k).cycleMart q γ (k + j) m := by
  obtain ⟨a, ha, hw⟩ := exists_fUp_lower_power_bound hq
  refine ⟨a, ha, fun A m _ {k} hk hpath {ℓ} hℓ r => ?_⟩
  obtain ⟨j, f, hf, he⟩ := exists_resumeAt_cycle_injection A m hk hpath r
  let J := (resumeAt A k).explore m (k + j)
  let I := {D : dualBallCycles m.toRootedMap r // InCutHole (A.explore m k) D.val}
  let : Finite I := Finite.of_injective f hf
  let : Fintype I := Fintype.ofFinite I
  let W (i : Fin J.holes.length) := fUp q γ (J.holes[i.val].length / 2)
  have V := frontier_of_reachable (perimeter_pos m) (explore_reachable (resumeAt A k) m (k + j))
  have hkpos (i : Fin J.holes.length) : 0 < J.holes[i.val].length / 2 :=
    hole_halfPerimeter_pos V (List.getElem_mem i.isLt)
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  let p := θ + 3 / 2
  have H (D : I) : (ℓ : ℝ) ^ p * (a * ((D.val.val.ncard : ℝ) / 2 / ℓ) ^ p) ≤ W (f D) := by
    have heven := cutRootedMap_even_perimeter V (List.getElem_mem (f D).isLt)
    have hlen : ((D.val.val.ncard : ℝ) / 2) = ((J.holes[(f D).val].length / 2 : ℕ) : ℝ) := by
      rw [he D]
      have h' : Even J.holes[(f D).val].length := by
        simpa only [cutRootedMap_perimeter] using heven
      obtain ⟨n, hn⟩ := h'
      rw [hn, show (n + n) / 2 = n by omega, Nat.cast_add]
      ring
    rw [hlen, Real.div_rpow (by positivity) hℓ'.le,
      show (ℓ : ℝ) ^ p * (a * (((J.holes[(f D).val].length / 2 : ℕ) : ℝ) ^ p /
        (ℓ : ℝ) ^ p)) = a * ((J.holes[(f D).val].length / 2 : ℕ) : ℝ) ^ p by
        field_simp [(Real.rpow_pos_of_pos hℓ' p).ne']]
    exact hw _ (hkpos (f D))
  refine ⟨j, ?_⟩
  rw [cutHolePower, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ D : I, W (f D) := Finset.sum_le_sum fun D _ => H D
    _ = ∑ i ∈ Finset.univ.image f, W i := (Finset.sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ ∑ i, W i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (fUp_positive hq (hkpos i)).le)
    _ = _ := by
      unfold EdgePeelingAlgorithm.cycleMart
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]


/-- Power of all ball cycles lying in holes of the actual first halted
cutoff exploration, at the specified radius. -/
noncomputable def cutoffLostPower (θ : ℝ) (ℓ cutoff : ℕ) (m : BMap) (r : ℕ) : ℝ :=
  if h : ∃ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k then
    cutHolePower θ ℓ ((cutoffLayerAlgorithm cutoff).explore m (Nat.find h)) r
  else 0

theorem cutoffLostPower_of_firstHalt {θ : ℝ} {ℓ cutoff k : ℕ} {m : BMap}
    (hk : FirstHalt (cutoffLayerAlgorithm cutoff) m k) (r : ℕ) :
    cutoffLostPower θ ℓ cutoff m r =
      cutHolePower θ ℓ ((cutoffLayerAlgorithm cutoff).explore m k) r := by
  let h : ∃ j, FirstHalt (cutoffLayerAlgorithm cutoff) m j := ⟨k, hk⟩
  rw [cutoffLostPower, dite_eq_left h, firstHalt_unique (Nat.find_spec h) hk]

/-- The ranked ball after erasing all cycles contained in halted holes. -/
noncomputable def cutHoleRank (θ : ℝ) (ℓ cutoff : ℕ) (m : BMap) (r : ℕ) :
    EllDec (θ + 3 / 2) :=
  rankFamily (θ + 3 / 2) fun D : dualBallCycles m.toRootedMap r =>
    if ∃ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k ∧
        InCutHole ((cutoffLayerAlgorithm cutoff).explore m k) D.val
    then 0 else (D.val.ncard : ℝ) / 2 / ℓ

/-- The geometric readout may use any witness of the first cutoff halt. -/
theorem cutHoleRank_of_firstHalt {m : BMap} {cutoff n : ℕ}
    (hn : FirstHalt (cutoffLayerAlgorithm cutoff) m n) (θ : ℝ) (ℓ r : ℕ) :
    cutHoleRank θ ℓ cutoff m r =
      rankFamily (θ + 3 / 2) fun D : dualBallCycles m.toRootedMap r =>
        if InCutHole ((cutoffLayerAlgorithm cutoff).explore m n) D.val
        then 0 else (D.val.ncard : ℝ) / 2 / ℓ := by
  unfold cutHoleRank
  congr 1
  funext D
  have he : (∃ j, FirstHalt (cutoffLayerAlgorithm cutoff) m j ∧
        InCutHole ((cutoffLayerAlgorithm cutoff).explore m j) D.val) ↔
      InCutHole ((cutoffLayerAlgorithm cutoff).explore m n) D.val := by
    constructor
    · rintro ⟨j, hj, hD⟩
      rwa [firstHalt_unique hj hn] at hD
    · exact fun h => ⟨n, hn, h⟩
  rw [he]

/-- The geometric discard bounds the ranking error for the actual
dual-ball readout. -/
theorem dist_cutHoleRank_rpow_le_cutoffLostPower {θ : ℝ} (hp : 1 ≤ θ + 3 / 2)
    (ℓ cutoff : ℕ) (m : BMap) [Finite m.Dart] (r : ℕ) :
    dist (rankFamily (θ + 3 / 2) fun D : dualBallCycles m.toRootedMap r =>
        (D.val.ncard : ℝ) / 2 / ℓ) (cutHoleRank θ ℓ cutoff m r) ^ (θ + 3 / 2) ≤
      cutoffLostPower θ ℓ cutoff m r := by
  obtain ⟨k, hk, _⟩ := cutoffLayerAlgorithm_stops m cutoff
  let C := cutoffLayerAlgorithm cutoff
  have hex : ∃ n, C.next m (C.explore m n) = none := ⟨k, hk⟩
  let n := Nat.find hex
  have hhalt : FirstHalt C m n := ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  let I := dualBallCycles m.toRootedMap r
  let S : Set I := {D | InCutHole (C.explore m n) D.val}
  let x (D : I) := (D.val.ncard : ℝ) / 2 / ℓ
  let z (D : I) := if D ∈ S then 0 else x D
  obtain ⟨j, e, _⟩ := exists_dualBallCycles_equiv_holes m r
  let : Finite I := Finite.of_injective e.symm e.symm.injective
  have hx (D : I) : 0 ≤ x D := by dsimp [x]; positivity
  have hz (D : I) : 0 ≤ z D := by dsimp [z]; split <;> simp [hx]
  have hle (D : I) : z D ≤ x D := by dsimp [z]; split <;> simp [hx]
  rw [cutHoleRank_of_firstHalt hhalt, cutoffLostPower_of_firstHalt hhalt, cutHolePower]
  refine (T68.dist_rankFamily_rpow_le_of_le hp x z hz hle Summable.of_finite).trans_eq ?_
  change _ = ∑' D : S, x D ^ (θ + 3 / 2)
  rw [← Summable.tsum_sub (g := fun D => z D ^ (θ + 3 / 2)) Summable.of_finite Summable.of_finite,
    tsum_subtype S (fun D => x D ^ (θ + 3 / 2))]
  apply tsum_congr
  intro D
  by_cases h : D ∈ S
  · simp [z, h, Real.zero_rpow (zero_lt_one.trans_le hp).ne', x]
  · simp [z, h]

/-- Ordinary Boltzmann control of the sum over all ball cycles in the
halted cutoff holes, simultaneously at every radius. -/
theorem exists_cutoffLostPower_tail_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ cutoff : ℕ, ∀ {ε : ℝ}, 0 < ε →
      (∀ᵐ m ∂boltzmannLaw q ℓ, ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d) →
      boltzmannLaw q ℓ {m | ∃ r, ε ≤ cutoffLostPower θ ℓ cutoff m r} ≤
        ENNReal.ofReal (C * cutoff / ℓ / ε) := by
  obtain ⟨a, ha, hcomp⟩ := exists_resumeAt_cycleMart_ge_cutHolePower hq
  obtain ⟨C, hC, htail⟩ := exists_cutoff_resumed_power_tail_bound hq
  refine ⟨C / a, div_pos hC ha, fun {ℓ} hℓ cutoff {ε} hε hpath => ?_⟩
  have H := htail hℓ cutoff (fun m r => a * cutoffLostPower θ ℓ cutoff m r)
    (a * ε) (mul_pos ha hε) ?_
  · calc
      _ ≤ _ := measure_mono fun m hm => by
        obtain ⟨r, hr⟩ := hm
        exact ⟨r, mul_le_mul_of_nonneg_left hr ha.le⟩
      _ ≤ _ := H
      _ = _ := by congr 1; ring
  · filter_upwards [hpath, P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm hfin k hk r
    let : Finite m.Dart := hfin
    simpa only [cutoffLostPower_of_firstHalt hk] using
      hcomp (cutoffLayerAlgorithm cutoff) m hk.2 (hm k hk) hℓ r


/-- The same geometric discard has vanishing probability in the
pointed law when the cutoff is a sufficiently small fraction of the
starting perimeter. -/
theorem eventually_pointedBoltzmann_cutoffLostPower_small
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hpath : ∀ ℓ cutoff, ∀ᵐ m ∂boltzmannLaw q ℓ,
      ∀ k, FirstHalt (cutoffLayerAlgorithm cutoff) m k →
        ∀ d ∈ ((cutoffLayerAlgorithm cutoff).explore m k).sides,
          ExploredPath ((cutoffLayerAlgorithm cutoff).explore m k)
            (faceHeight m.toRootedMap (m.leftFace d)) d)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ cutoff : ℕ, (cutoff : ℝ) ≤ δ * (n + 1) →
      pointedBoltzmannLaw q (n + 1)
        {p | ∃ r, ε ≤ cutoffLostPower θ (n + 1) cutoff p.map r} < ENNReal.ofReal η := by
  obtain ⟨C, hC, htail⟩ := exists_cutoffLostPower_tail_le hq
  obtain ⟨e, he, htransfer⟩ := eventually_pointedBoltzmann_small_of_ordinary_small hq hη
  let e' := min e 1
  have he' : 0 < e' := lt_min he zero_lt_one
  have het : e' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let δ : ℝ := e'.toReal * ε / C
  have hδ : 0 < δ := div_pos (mul_pos (ENNReal.toReal_pos he'.ne' het) hε) hC
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [htransfer] with n hn cutoff hcut
  apply hn {m | ∃ r, ε ≤ cutoffLostPower θ (n + 1) cutoff m r}
  refine (htail (Nat.succ_pos n) cutoff hε (hpath _ _)).trans ?_
  have hℓ : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hbound : C * cutoff / ((n + 1 : ℕ) : ℝ) / ε ≤ e'.toReal := by
    have H : (cutoff : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hcut
    calc
      _ ≤ C * (δ * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) / ε := by gcongr
      _ = _ := by dsimp [δ]; field_simp
  exact ((ENNReal.ofReal_le_ofReal hbound).trans_eq (ENNReal.ofReal_toReal het)).trans
    (min_le_left _ _)

end GrowthFragmentationMartingales.T68R
