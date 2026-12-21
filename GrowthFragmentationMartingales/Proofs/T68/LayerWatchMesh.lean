/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.UnlocalizedTurn
public import GrowthFragmentationMartingales.Proofs.T68.StoppedHistory

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

/-- Count watched steps to the first zero of the remaining-side count. -/
@[expose] noncomputable def layerTurnDuration (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) (r k : ℕ) : ℕ :=
  if h : ∃ n, watchedRemaining m pick r (k+n) = 0 then Nat.find h else 0

/-- The watched indices that separate successive dual layers. The mesh
stays at the cemetery index once the watched cycle dies. -/
@[expose] noncomputable def layerWatchStart (m : BMap)
    (pick : List (List m.Dart) → Option (List m.Dart)) : ℕ → ℕ
  | 0 => 0
  | r+1 => layerWatchStart m pick r + layerTurnDuration m pick r (layerWatchStart m pick r)

theorem layerWatchStart_eq_sum (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart))
    (r : ℕ) :
    layerWatchStart m pick r =
      ∑ i ∈ Finset.range r, layerTurnDuration m pick i (layerWatchStart m pick i) := by
  induction r with
  | zero => simp [layerWatchStart]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem layerTurnDuration_eq {m : BMap}
    {pick : List (List m.Dart) → Option (List m.Dart)} {r k n : ℕ}
    (hzero : watchedRemaining m pick r (k+n) = 0)
    (hbefore : ∀ i < n, watchedRemaining m pick r (k+i) ≠ 0) :
    layerTurnDuration m pick r k = n := by
  let h : ∃ n, watchedRemaining m pick r (k+n) = 0 := ⟨n,hzero⟩
  rw [layerTurnDuration, dite_eq_left h]
  exact le_antisymm (Nat.find_min' h hzero) (le_of_not_gt (fun hn => hbefore _ hn (Nat.find_spec h)))

/-- At each live mesh boundary the cycle is uniform at its designated
height. Any watched index before it still has a side below that height. -/
theorem layerWatchStart_spec {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (r : ℕ) :
    let k := layerWatchStart m pick r
    (∀ c, (layerAlgorithm.distSeq m pick k).2 = some c → ∀ a ∈ c, boundarySideHeight m a = r) ∧
    ∀ i < k, ∃ (s : ℕ) (b : List m.Dart) (a : m.Dart),
      layerAlgorithm.distSeq m pick i = (s, some b) ∧ a ∈ b ∧ boundarySideHeight m a < r := by
  induction r with
  | zero =>
    dsimp only [layerWatchStart]
    refine ⟨?_, by simp⟩
    intro c hc a ha
    have hc' : m.boundary = c := Option.some.inj hc
    subst c
    exact (faceHeight_eq_zero _ _).mpr ((boundary_mem (perimeter_pos m) _).mp ha)
  | succ r ih =>
    let k := layerWatchStart m pick r
    have ih := ih
    change (∀ c, (layerAlgorithm.distSeq m pick k).2 = some c → ∀ a ∈ c, boundarySideHeight m a = r) ∧
      ∀ i < k, ∃ (s : ℕ) (b : List m.Dart) (a : m.Dart),
        layerAlgorithm.distSeq m pick i = (s, some b) ∧ a ∈ b ∧ boundarySideHeight m a < r at ih
    change (∀ c, (layerAlgorithm.distSeq m pick (k+layerTurnDuration m pick r k)).2 = some c →
        ∀ a ∈ c, boundarySideHeight m a = r+1) ∧
      ∀ i < k+layerTurnDuration m pick r k, ∃ (s : ℕ) (b : List m.Dart) (a : m.Dart),
        layerAlgorithm.distSeq m pick i = (s, some b) ∧ a ∈ b ∧ boundarySideHeight m a < r+1
    have earlier (i : ℕ) (hi : i < k) : ∃ (s : ℕ) (b : List m.Dart) (a : m.Dart),
        layerAlgorithm.distSeq m pick i = (s, some b) ∧ a ∈ b ∧ boundarySideHeight m a < r+1 := by
      obtain ⟨s,b,a,hs,ha,hr⟩ := ih.2 i hi
      exact ⟨s,b,a,hs,ha,hr.trans_le (Nat.le_succ r)⟩
    cases hc : (layerAlgorithm.distSeq m pick k).2 with
    | none =>
      have hz : watchedRemaining m pick r (k+0) = 0 := by simp [watchedRemaining, hc]
      rw [layerTurnDuration_eq hz (by simp), Nat.add_zero, hc]
      exact ⟨by simp, earlier⟩
    | some c =>
      obtain ⟨n,_,hzero,hbefore,hend⟩ := exists_turn_completion_le_length hm pick hpick hc (ih.1 c hc)
      rw [layerTurnDuration_eq hzero hbefore]
      refine ⟨hend, fun i hi => ?_⟩
      by_cases hil : i < k
      · exact earlier i hil
      · let j := i-k
        have hj : j < n := by dsimp [j]; omega
        have hij : k+j = i := by dsimp [j]; omega
        have hR := hbefore j hj
        rw [hij] at hR
        cases hs : layerAlgorithm.distSeq m pick i with
        | mk s opt =>
          cases opt with
          | none => exact (hR (by simp [watchedRemaining, hs])).elim
          | some b =>
            rw [watchedRemaining, hs] at hR
            have hpos : 0 < b.countP (fun a => decide (boundarySideHeight m a = r)) :=
              Nat.pos_of_ne_zero hR
            obtain ⟨a,ha,he⟩ := List.countP_pos_iff.mp hpos
            exact ⟨s,b,a,rfl,ha,(of_decide_eq_true he).trans_lt (Nat.lt_succ_self r)⟩

/-- A live ordinary mesh boundary supplies the stopping slot for the
ordinary later-turn estimate. -/
theorem ordinaryStoppedLayer_of_layerWatchStart {m : BMap} [Finite m.Dart] {r n : ℕ}
    {c : List m.Dart} (hc : layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest
      (layerWatchStart m EdgePeelingAlgorithm.pickLargest r) = (n, some c)) :
    ∃ j, (layerAlgorithm.explore m n).holes[j]? = some c ∧ OrdinaryStoppedLayer r m n j := by
  let A := layerAlgorithm
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let k := layerWatchStart m pick r
  have H := layerWatchStart_spec (finite_hasFiniteApproximants m) pick
    (fun _ _ => List.mem_of_find?_eq_some) r
  have hc' := distSeq_mem_at_start A m pick (fun _ _ => List.mem_of_find?_eq_some) k hc
  obtain ⟨j,hj,hget⟩ := List.getElem_of_mem hc'
  have he : (A.explore m n).holes[j]? = some c := by rw [List.getElem?_eq_getElem hj, hget]
  refine ⟨j,he,ordinaryStoppedLayer_iff.mpr ⟨k,c,hc,he,?_,?_⟩⟩
  · intro a ha
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
    exact (exploredHeight_eq (layerAlgorithm_exploredPath m n _ (V.right_side _ hc' _ ha))).trans
      (congrArg (fun x : ℕ => (x : WithTop ℕ)) (H.1 c (congrArg Prod.snd hc) a ha))
  · intro i hi
    obtain ⟨s,b,a,hs,ha,hl⟩ := H.2 i hi
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m s)
    have hb := distSeq_mem_at_start A m pick (fun _ _ => List.mem_of_find?_eq_some) i hs
    refine ⟨s,b,a,hs,ha,?_⟩
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m s _ (V.right_side _ hb _ ha))]
    exact WithTop.coe_lt_coe.mpr hl

/-- The probability of a large normalized error on an ordinary mesh turn
is uniformly small when its starting perimeter exceeds a fixed cutoff. -/
theorem exists_measure_ordinary_mesh_turn_error_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε ρ : ℝ≥0∞} (hε : 0 < ε) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ r : ℕ,
      boltzmannLaw q ℓ {u |
        let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
        let k := layerWatchStart u pick r
        let p := layerAlgorithm.perimLargest u k
        K ≤ p ∧ (ε ≤ edist ((layerTurnDuration u pick r k : ℝ) / p) (2 / aq q γ) ∨
          ∃ i ≤ layerTurnDuration u pick r k, η < |(layerAlgorithm.perimLargest u (k+i) : ℝ) / p - 1|)} ≤ ρ := by
  obtain ⟨K,H⟩ := exists_measure_ordinary_stopped_turn_failure_le hq hθ hε hρ hη
  refine ⟨K+1, Nat.succ_pos _, ?_⟩
  intro ℓ hℓ r
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := N12.boltzmannLaw_prob q hℓ (partWfull_pos hq hℓ)
    (partWfull_ne_top hq hℓ).lt_top
  refine (measure_mono_ae ?_).trans ((H ℓ r).trans ?_)
  · filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m hm
    let : Finite m.Dart := hm.1
    let A := layerAlgorithm
    let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
    let k := layerWatchStart m pick r
    intro hbad
    change K+1 ≤ A.perimLargest m k ∧
      (ε ≤ edist ((layerTurnDuration m pick r k : ℝ) / (A.perimLargest m k)) (2 / aq q γ) ∨
        ∃ i ≤ layerTurnDuration m pick r k,
          η < |(A.perimLargest m (k+i) : ℝ) / A.perimLargest m k - 1|) at hbad
    cases hs : A.distSeq m pick k with
    | mk n opt =>
      cases opt with
      | none =>
        have hzero : A.perimLargest m k = 0 := by
          unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
          rw [hs]
          simp
        exact (Nat.not_succ_le_zero _ (hzero ▸ hbad.1)).elim
      | some b =>
        obtain ⟨j,hj,hS⟩ := ordinaryStoppedLayer_of_layerWatchStart hs
        have hper : A.perimLargest m k = b.length / 2 := by
          unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
          rw [hs]
          simp
        refine ⟨n,j,k,b,⟨hS,?_⟩,hs,hj,?_,?_⟩
        · intro d hd
          have he := Option.some.inj (hd.symm.trans hj)
          subst d
          exact (Nat.le_succ K).trans (hper ▸ hbad.1)
        · intro i hi
          obtain ⟨s,c,a,hseq,ha,hl⟩ := (layerWatchStart_spec (finite_hasFiniteApproximants m)
            pick (fun _ _ => List.mem_of_find?_eq_some) r).2 i hi
          have hc := distSeq_mem_at_start A m pick (fun _ _ => List.mem_of_find?_eq_some) i hseq
          have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m s)
          refine ⟨s,c,a,hseq,ha,?_⟩
          rw [exploredHeight_eq (layerAlgorithm_exploredPath m s _ (V.right_side _ hc _ ha))]
          exact WithTop.coe_lt_coe.mpr hl
        · rintro ⟨d,hzero,hbefore,hgood,hwin⟩
          have H := hbad.2
          rw [layerTurnDuration_eq hzero hbefore, hper] at H
          rcases H with H | ⟨i,hi,hbad⟩
          · exact (not_lt_of_ge H) hgood
          · exact (not_lt_of_ge (hwin i hi)) hbad
  · have h : μ {u | ∃ n j, OrdinaryStoppedLayerAbove r K u n j} ≤ 1 := prob_le_one
    exact (mul_le_mul_left h ρ).trans_eq (one_mul _)

private theorem ordinary_watchedRemaining_eq_of_iso {m u : BMap} [Finite m.Dart]
    (hiso : m.Iso u) (r i : ℕ) :
    watchedRemaining m EdgePeelingAlgorithm.pickLargest r i =
      watchedRemaining u EdgePeelingAlgorithm.pickLargest r i := by
  let A := layerAlgorithm
  let pick := @EdgePeelingAlgorithm.pickLargest
  have hfin : Finite u.Dart := by obtain ⟨f,_,_⟩ := hiso; exact Finite.of_equiv _ f
  let : Finite u.Dart := hfin
  cases hs : A.distSeq m pick i with
  | mk n c =>
    obtain ⟨f, hf⟩ := explore_same_of_finiteIso A hiso n
    have H := P66.distSeq_map_of_history_iso A layerAlgorithm_exhaustive pick pick
      (fun h => List.mem_of_find?_eq_some h) hf (P66.pickLargest_map (across f))
      i hs le_rfl
    change layerAlgorithm.distSeq u EdgePeelingAlgorithm.pickLargest i = (n, c.map (List.map (across f))) at H
    change layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest i = (n,c) at hs
    simp only [watchedRemaining, hs, H]
    cases c with
    | none => rfl
    | some c =>
      have hc := distSeq_mem_at_start A m pick (fun _ _ => List.mem_of_find?_eq_some) i hs
      have hv := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
      have hu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
      have hc' : c.map (across f) ∈ (A.explore u n).holes := by
        rw [hf.holes]
        exact List.mem_map_of_mem hc
      suffices he : c.countP (fun a => decide (boundarySideHeight m a = r)) =
          (c.map (across f)).countP (fun a => decide (boundarySideHeight u a = r)) by simpa using he
      rw [List.countP_map]
      apply List.countP_congr
      intro a ha
      have H := exploredHeight_across hf hv (hv.right_side c hc a ha)
      rw [exploredHeight_eq (layerAlgorithm_exploredPath m n _ (hv.right_side c hc a ha)),
        exploredHeight_eq (layerAlgorithm_exploredPath u n _
          (hu.right_side _ hc' _ (List.mem_map_of_mem ha)))] at H
      have he := WithTop.coe_inj.mp H
      simp only [Function.comp_apply]
      rw [show boundarySideHeight u (across f a) = boundarySideHeight m a from he]

theorem ordinary_layerTurnDuration_eq_of_iso {m u : BMap} [Finite m.Dart]
    (hiso : m.Iso u) (r k : ℕ) :
    layerTurnDuration m EdgePeelingAlgorithm.pickLargest r k =
      layerTurnDuration u EdgePeelingAlgorithm.pickLargest r k := by
  simp only [layerTurnDuration, ordinary_watchedRemaining_eq_of_iso hiso]

theorem ordinary_layerWatchStart_eq_of_iso {m u : BMap} [Finite m.Dart]
    (hiso : m.Iso u) (r : ℕ) :
    layerWatchStart m EdgePeelingAlgorithm.pickLargest r =
      layerWatchStart u EdgePeelingAlgorithm.pickLargest r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [layerWatchStart, ih, ordinary_layerTurnDuration_eq_of_iso hiso]

theorem aemeasurable_finiteMap_observable {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Countable Y] {q : ℕ → NNReal} (ℓ : ℕ)
    (F : BMap → Y) (F₀ : Y)
    (hF : ∀ {m u : BMap}, Finite m.Dart → m.Iso u → F m = F u) :
    AEMeasurable F (boltzmannLaw q ℓ) := by
  let v (x : allMapClasses ℓ) := Quotient.out x.val
  let S := ⋃ x : allMapClasses ℓ, {u : BMap | (v x).Iso u}
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  have hm (x : allMapClasses ℓ) : MeasurableSet {u : BMap | (v x).Iso u} := by
    let : Finite (v x).Dart := allMapClasses_out_finite x
    exact measurable_finiteIsoClass (v x)
  let Y' (m : BMap) := if m ∈ S then F m else F₀
  refine ⟨Y', ?_, (P64.ae_exists_positive_class q ℓ).mono fun u ⟨x, _, hu⟩ =>
    (ite_eq_left (show u ∈ S from mem_iUnion.mpr ⟨x,hu⟩)).symm⟩
  apply measurable_to_countable'
  intro k
  let J := {x : allMapClasses ℓ // F (v x) = k}
  have he : Y' ⁻¹' {k} = (⋃ x : J, {u : BMap | (v x.val).Iso u}) ∪ if k = F₀ then Sᶜ else ∅ := by
    ext u
    by_cases h : u ∈ S
    · obtain ⟨x,hx⟩ := mem_iUnion.mp h
      constructor
      · intro hu
        have htest : F u = k := by simpa [Y',h] using hu
        exact Or.inl (mem_iUnion.mpr ⟨⟨x,(hF (allMapClasses_out_finite x) hx).trans htest⟩,hx⟩)
      · rintro (hu | hu)
        · obtain ⟨x,hx⟩ := mem_iUnion.mp hu
          simpa [Y',h] using (hF (allMapClasses_out_finite x.val) hx).symm.trans x.property
        · by_cases hk : k = F₀ <;> simp [hk,h] at hu
    · have hnot : u ∉ ⋃ x : J, {u : BMap | (v x.val).Iso u} := by
        rintro hu
        obtain ⟨x,hx⟩ := mem_iUnion.mp hu
        exact h (mem_iUnion.mpr ⟨x.val,hx⟩)
      by_cases hk : F₀ = k
      · subst k
        simp [Y',h,hnot]
      · simp [Y',h,hnot,hk,Ne.symm hk]
  rw [he]
  exact (MeasurableSet.iUnion (fun x : J => hm x.val)).union
    (by split; exact (MeasurableSet.iUnion hm).compl; exact MeasurableSet.empty)

/-- The ordinary random mesh and its spacings admit measurable versions
under each Boltzmann law. -/
theorem aemeasurable_ordinary_layerMesh {q : ℕ → NNReal} (ℓ r : ℕ) :
    AEMeasurable (fun m => layerWatchStart m EdgePeelingAlgorithm.pickLargest r) (boltzmannLaw q ℓ) ∧
    AEMeasurable (fun m => layerTurnDuration m EdgePeelingAlgorithm.pickLargest r
      (layerWatchStart m EdgePeelingAlgorithm.pickLargest r)) (boltzmannLaw q ℓ) := by
  constructor
  · apply aemeasurable_finiteMap_observable ℓ _ 0
    intro m u hm h
    let : Finite m.Dart := hm
    exact ordinary_layerWatchStart_eq_of_iso h r
  · apply aemeasurable_finiteMap_observable ℓ _ 0
    intro m u hm h
    let : Finite m.Dart := hm
    rw [ordinary_layerWatchStart_eq_of_iso h r, ordinary_layerTurnDuration_eq_of_iso h]

end GrowthFragmentationMartingales.T68
