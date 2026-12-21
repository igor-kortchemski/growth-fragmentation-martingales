/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedSiblingLaw
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBirthCode
public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationScaling
public import GrowthFragmentationMartingales.Proofs.T68R.BranchActivation
public import GrowthFragmentationMartingales.Proofs.T68R.PointedTransfer

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.T68 GrowthFragmentationMartingales.T68R
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

private theorem daughterHalfPerim_eq_of_finite_history {m u : BMap} [Finite m.Dart]
    {N birth slot i : ℕ} (hi : birth + i ≤ N) {f : m.Dart → u.Dart}
    (hf : IsIso f (layerAlgorithm.explore m N) (layerAlgorithm.explore u N)) :
    daughterHalfPerim u birth slot i = daughterHalfPerim m birth slot i := by
  simp only [daughterHalfPerim, daughterAt_map hi hf, Option.map_map, Function.comp_def, List.length_map]

private theorem daughterPerim_prefix_eq_of_live_at_count {m u : BMap} [Finite m.Dart]
    (hu : HasFiniteApproximants u) {N birth slot k I : ℕ} (hk : birth + k ≤ N)
    (hcount : daughterPeels u birth slot k = I)
    {f : m.Dart → u.Dart} (hf : IsIso f (layerAlgorithm.explore m N) (layerAlgorithm.explore u N))
    {i : ℕ} (hi : i ≤ I) :
    daughterPerim m birth slot i = daughterPerim u birth slot i := by
  obtain ⟨j, hj, hjc⟩ : ∃ j ≤ k, daughterPeels u birth slot j = i := by
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨k, le_rfl, hcount⟩
    · obtain ⟨j, hj, he⟩ := exists_daughterOwnHit_before (hcount.symm ▸ hi)
      exact ⟨j, hj.le, he.1⟩
  have hN := (Nat.add_le_add_left hj birth).trans hk
  have hm := daughterPeels_eq_of_historyIso (birth := birth) (slot := slot) hN hf
  calc
    daughterPerim m birth slot i = daughterHalfPerim m birth slot j :=
      (hm.trans hjc) ▸ daughterPerim_eq_at_count (finite_hasFiniteApproximants m) birth slot j
    _ = daughterHalfPerim u birth slot j := (daughterHalfPerim_eq_of_finite_history hN hf).symm
    _ = daughterPerim u birth slot i := hjc ▸ (daughterPerim_eq_at_count hu birth slot j).symm

/-- For the pointed law the bad daughter windows vanish uniformly in
the integer cutoff, along any deterministic diverging perimeters. -/
theorem tendsto_pointed_retainedSplit_window_error_at_moving_cutoffs
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hInf : Tendsto p atTop atTop) (K : ℕ → ℕ) (a : List Bool) (bit : Bool)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun n => pointedBoltzmannLaw q (p n) {w | ∃ t j,
      RetainedSplitSlot layerAlgorithm (K n) a bit w.map (t + 1) j ∧
      ε * p n ≤ daughterHalfPerim w.map (t + 1) j 0 ∧
      (daughterHalfPerim w.map (t + 1) j 0 : ℝ) ≤ M * p n ∧
      DaughterWindowBad w.map (t + 1) j (δ * p n)}) atTop (𝓝 0) := by
  let E (l k : ℕ) := {u : BMap | ∃ t j, RetainedSplitSlot layerAlgorithm k a bit u (t + 1) j ∧
    ε * l ≤ daughterHalfPerim u (t + 1) j 0 ∧
    (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M * l ∧
    DaughterWindowBad u (t + 1) j (δ * l)}
  have hord (η : ℝ≥0∞) (hη : 0 < η) :
      ∀ᶠ l in atTop, ∀ k, boltzmannLaw q l (E l k) < η := by
    classical
    let J (l : ℕ) := if h : ∃ k, η ≤ boltzmannLaw q l (E l k) then h.choose else 0
    have H := (tendsto_ordinary_retainedSplit_window_error hq hθ J a bit hε hM hδ).eventually
      (Iio_mem_nhds hη)
    filter_upwards [H] with l hl k
    by_contra! h
    let hbad : ∃ k, η ≤ boltzmannLaw q l (E l k) := ⟨k, h⟩
    exact (not_lt_of_ge hbad.choose_spec) (by simpa only [J, dite_eq_left hbad] using hl)
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
  obtain ⟨v, hv, hvη⟩ := exists_between hη
  have hvtop : v ≠ ⊤ := ne_top_of_lt hvη
  obtain ⟨e, he, htransfer⟩ :=
    eventually_pointedBoltzmann_small_of_ordinary_small hq (ENNReal.toReal_pos hv.ne' hvtop)
  have hpt : ∀ᶠ l in atTop, ∀ B : Set BMap, boltzmannLaw q l B ≤ e →
      pointedBoltzmannLaw q l {w | w.map ∈ B} < v := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp htransfer
    filter_upwards [eventually_ge_atTop (N + 1)] with l hl B hB
    have heq : l - 1 + 1 = l := by omega
    exact ENNReal.ofReal_toReal hvtop ▸ heq ▸ hN (l - 1) (by omega) B (heq.symm ▸ hB)
  filter_upwards [hInf.eventually (hord e he), hInf.eventually hpt] with n hn hm
  exact (hm (E (p n) (K n)) (hn (K n)).le).trans hvη

/-- Under any pointed coupling, every retained split at a countable family of cutoffs in a compact
rescaled mass range has good own-peel windows on a common subsequence. -/
theorem exists_subseq_pointed_retainedSplit_good_windows_family
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hInf : Tendsto p atTop atTop)
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → PMap} (hX : ∀ n, MeasurePreserving (X n) μ (pointedBoltzmannLaw q (p n)))
    {I : Type*} [Countable I] (K : I → ℕ → ℕ) (ε M δ : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) (hδ : ∀ i, 0 < δ i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ (i : I) (a : List Bool) (bit : Bool),
      ∀ᶠ n in atTop, ∀ t j,
        RetainedSplitSlot layerAlgorithm (K i (φ n)) a bit (X (φ n) w).map (t + 1) j →
        ε i * p (φ n) ≤ daughterHalfPerim (X (φ n) w).map (t + 1) j 0 →
        (daughterHalfPerim (X (φ n) w).map (t + 1) j 0 : ℝ) ≤ M i * p (φ n) →
        ¬ DaughterWindowBad (X (φ n) w).map (t + 1) j (δ i * p (φ n)) := by
  let B (i : I × List Bool × Bool) (n : ℕ) := {u : PMap | ∃ t j,
    RetainedSplitSlot layerAlgorithm (K i.1 n) i.2.1 i.2.2 u.map (t + 1) j ∧
    ε i.1 * p n ≤ daughterHalfPerim u.map (t + 1) j 0 ∧
    (daughterHalfPerim u.map (t + 1) j 0 : ℝ) ≤ M i.1 * p n ∧
    DaughterWindowBad u.map (t + 1) j (δ i.1 * p n)}
  let E (i : I × List Bool × Bool) (n : ℕ) := X n ⁻¹' B i n
  have h (i : I × List Bool × Bool) : Tendsto (fun n => μ (E i n)) atTop (𝓝 0) := by
    have H := tendsto_pointed_retainedSplit_window_error_at_moving_cutoffs hq hθ hInf (K i.1) i.2.1 i.2.2
      (hε i.1) (hM i.1) (hδ i.1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) fun n => ?_
    exact measure_preimage_le_of_map (hX n).measurable.aemeasurable (hX n).map_eq _
  obtain ⟨φ, hφ, hgood⟩ := exists_subseq_ae_eventually_notMem E h
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hgood] with w hw i a bit
  filter_upwards [hw (i, a, bit)] with n hn t j hs hlo hhi hbad
  exact hn ⟨t, j, hs, hlo, hhi, hbad⟩

/-- Under any pointed coupling, every retained split in a compact
rescaled mass range has good own-peel windows on a common subsequence. -/
theorem exists_subseq_pointed_retainedSplit_good_windows
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hInf : Tendsto p atTop atTop) (K : ℕ → ℕ)
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → PMap} (hX : ∀ n, MeasurePreserving (X n) μ (pointedBoltzmannLaw q (p n)))
    {I : Type*} [Countable I] (ε M δ : I → ℝ)
    (hε : ∀ i, 0 < ε i) (hM : ∀ i, 0 < M i) (hδ : ∀ i, 0 < δ i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ (i : I) (a : List Bool) (bit : Bool),
      ∀ᶠ n in atTop, ∀ t j,
        RetainedSplitSlot layerAlgorithm (K (φ n)) a bit (X (φ n) w).map (t + 1) j →
        ε i * p (φ n) ≤ daughterHalfPerim (X (φ n) w).map (t + 1) j 0 →
        (daughterHalfPerim (X (φ n) w).map (t + 1) j 0 : ℝ) ≤ M i * p (φ n) →
        ¬ DaughterWindowBad (X (φ n) w).map (t + 1) j (δ i * p (φ n)) :=
  exists_subseq_pointed_retainedSplit_good_windows_family hq hθ hInf hX (fun _ => K)
    ε M δ hε hM hδ

/-- A good window of own peels gives the actual sibling continuation
on any map with finite approximants, including infinite tagged maps.
The returned half-perimeters differ from their birth values by less
than the window tolerance. -/
theorem exists_siblingContinuationStop_of_good_windows_of_approximants
    {m : BMap} (hm : HasFiniteApproximants m) {t cutoff : ℕ} {a : List Bool} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (slot : Bool → ℕ)
    (ha : ∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b))
    {s : ℝ} (hs : s ≤ (cutoff : ℝ) + 1)
    (hgap : ∀ b, (cutoff : ℝ) + s ≤ daughterHalfPerim m (t + 1) (slot b) 0)
    (hwin : ∀ b, ¬ DaughterWindowBad m (t + 1) (slot b) s) :
    ∃ n k, SiblingContinuationStop cutoff a m n k ∧
      ∀ b, ∃ i : Fin (layerAlgorithm.explore m n).holes.length,
        retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a ++ [b]) ∧
        |(((layerAlgorithm.explore m n).holes[i.val].length / 2 : ℕ) : ℝ) -
          daughterHalfPerim m (t+1) (slot b) 0| < s := by
  let r := boundarySideHeight m d
  let p (b : Bool) := daughterHalfPerim m (t + 1) (slot b) 0
  obtain ⟨n, hn⟩ := exists_firstSettled m hm (r + 1)
  have hlo (b : Bool) : s ≤ p b := (le_add_of_nonneg_left (Nat.cast_nonneg cutoff)).trans (hgap b)
  have hpos (b : Bool) : 0 < daughterPerim m (t+1) (slot b) (2 * p b) := by
    by_contra! h
    have hz : daughterPerim m (t+1) (slot b) (2 * p b) = 0 := Nat.eq_zero_of_le_zero h
    apply hwin b
    left
    refine ⟨2 * p b, le_rfl, ?_⟩
    simpa [hz, p] using hlo b
  have hk (b : Bool) : ∃ k, daughterPeels m (t+1) (slot b) k = 2 * p b := by
    by_contra! h
    have hz : ¬∃ k, DaughterOwnHit m (t+1) (slot b) (2*p b)
        (daughterHalfPerim m (t+1) (slot b) k) k := fun ⟨k, hk⟩ => h k hk.1
    have hz' := hpos b
    rw [daughterPerim, dite_eq_right hz] at hz'
    exact (lt_irrefl 0) hz'
  choose k hk using hk
  let N := max n (t + 1 + max (k false) (k true))
  have hN : n ≤ N := le_max_left _ _
  have htn : t + 1 ≤ N := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hkN (b : Bool) : t + 1 + k b ≤ N := by
    cases b
    · exact (Nat.add_le_add_left (le_max_left _ _) _).trans (le_max_right _ _)
    · exact (Nat.add_le_add_left (le_max_right _ _) _).trans (le_max_right _ _)
  obtain ⟨v, hv, f, hf⟩ := exists_finite_explore_same layerAlgorithm m hm N
  let : Finite v.Dart := hv
  have hnext := (P66.peelHistoryMap_of_historyIso layerAlgorithm hf).next t (Nat.le_of_succ_le htn)
  rw [hd] at hnext
  cases hstep : layerAlgorithm.next v (layerAlgorithm.explore v t) with
  | none => simp [hstep] at hnext
  | some e =>
    rw [hstep, Option.map_some, Option.some.injEq] at hnext
    obtain ⟨ce, hce, hec⟩ := layerAlgorithm.mem_hole v _ _ hstep
    obtain ⟨cd, hcd, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
    let V (u : BMap) (i : ℕ) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u i)
    have hheight : boundarySideHeight v e = r := by
      have hh := exploredHeight_across (finite_history_prefix_iso layerAlgorithm (Nat.le_of_succ_le htn) hf)
        (V v t) ((V v t).right_side ce hce e hec)
      rw [← hnext, exploredHeight_eq (layerAlgorithm_exploredPath v t _ ((V v t).right_side ce hce e hec)),
        exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm t _ ((V m t).right_side cd hcd d hdc))]
        at hh
      exact WithTop.coe_injective hh.symm
    have hne := finite_history_prefix_iso layerAlgorithm hN hf
    have hnv : FirstSettled v (boundarySideHeight v e + 1) n := by
      rw [hheight]
      exact (firstSettled_iff_of_same ⟨f, hne⟩).mpr hn
    have hav (b : Bool) : RetainedSplitSlot layerAlgorithm cutoff a b v (t + 1) (slot b) :=
      (retainedSplitSlot_iff_of_finite_history ⟨f, finite_history_prefix_iso layerAlgorithm htn hf⟩).mpr (ha b)
    have hper (b : Bool) : daughterHalfPerim v (t+1) (slot b) 0 = p b :=
      (daughterHalfPerim_eq_of_finite_history (Nat.add_zero (t+1) ▸ htn) hf).symm
    have hg (b : Bool) : (cutoff : ℝ) + s ≤ daughterHalfPerim v (t+1) (slot b) 0 := hper b ▸ hgap b
    have hw (b : Bool) : ¬ DaughterWindowBad v (t+1) (slot b) s := by
      have eq (i : ℕ) (hi : i ≤ 2*p b) := daughterPerim_prefix_eq_of_live_at_count hm (hkN b) (hk b) hf hi
      simp only [DaughterWindowBad, hper]
      rintro (⟨i, hi, hbad⟩ | ⟨i, hi, hbad⟩)
      · exact hwin b (Or.inl ⟨i, hi, eq i hi ▸ hbad⟩)
      · exact hwin b (Or.inr ⟨i, hi, (eq i hi.le) ▸ (eq (i+1) (Nat.succ_le_of_lt hi)) ▸ hbad⟩)
    choose J hlabel hlevel herr using fun b =>
      exists_continuationSlot_of_good_window hstep hnv (hav b).2 hs (hg b) (hw b)
    have ht : t + 1 ≤ n := by
      by_contra! h
      have hh := layerSettled_mono_time hm (Nat.lt_succ_iff.mp h) hn.1 cd hcd d hdc
      rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm t _ ((V m t).right_side cd hcd d hdc))]
        at hh
      exact (Nat.not_succ_le_self r) (WithTop.coe_le_coe.mp hh)
    have hvstop : SiblingContinuationStop cutoff a v n (J false).val := by
      refine ⟨t, boundarySideHeight v e, e, slot, (fun b => (J b).val), ht, hstep, ?_, hnv, rfl, hav, ?_⟩
      · exact exploredHeight_eq (layerAlgorithm_exploredPath v t _ ((V v t).right_side ce hce e hec))
      · intro b
        let c := (layerAlgorithm.explore v n).holes[(J b).val]
        refine ⟨hlabel b, c, List.getElem?_eq_getElem (J b).isLt, fun z hz => ?_⟩
        rw [exploredHeight_eq (layerAlgorithm_exploredPath v n _
          ((V v n).right_side c (List.getElem_mem (J b).isLt) z hz))]
        exact congrArg (fun r : ℕ => (r : WithTop ℕ)) (hlevel b z hz)
    refine ⟨n, (J false).val, (siblingContinuationStop_iff_of_finite_history ⟨f, hne⟩).mp hvstop, ?_⟩
    intro b
    have hj : (J b).val < (layerAlgorithm.explore m n).holes.length :=
      (same_hole_count (show (layerAlgorithm.explore v n).Same _ from ⟨f, hne⟩)) ▸ (J b).isLt
    refine ⟨⟨(J b).val, hj⟩, (retainedSlotAddress_eq_of_finite_history ⟨f, hne⟩).trans (hlabel b), ?_⟩
    have hlen : (layerAlgorithm.explore m n).holes[(J b).val].length =
        (layerAlgorithm.explore v n).holes[(J b).val].length := by
      have he := congrArg (fun l : List (List m.Dart) => l[(J b).val]?) hne.holes
      rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem (J b).isLt,
        Option.map_some, Option.some.injEq] at he
      simp only [he, List.length_map]
    simpa only [hlen, hper] using herr b

/-- The selected sibling history has the same activation height as
the split code read from the ambient binary birth marks. -/
theorem exists_splitCode_of_siblingContinuationStop {m : BMap}
    (hm : HasFiniteApproximants m) {l cutoff n k : ℕ} {a : List Bool}
    (h : SiblingContinuationStop cutoff a m n k) :
    ∃ z : ℕ × ℕ × ℕ, FirstSettled m (z.1 + 1) n ∧
      retainedSplitCode a (retainedMarkedReadout l cutoff 0 0 [] m) = some z := by
  obtain ⟨t, r, d, slot, I, htn, hd, he, hn, hI, hslot, hrows⟩ := h
  obtain ⟨c, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
  let V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m t)
  have he' := exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm t _
    (V.right_side c hc d hdc))
  have hr : boundarySideHeight m d = r := WithTop.coe_injective (he'.symm.trans he)
  choose hi hh using fun b => retainedSlotAddress_spec (hslot b).2
  let B (b : Bool) := ((retainedAddresses layerAlgorithm m cutoff (t+1))[slot b]'(hi b)).1
  have hb (b : Bool) : (B b, some (a ++ [b])) ∈ retainedAddresses layerAlgorithm m cutoff (t+1) := by
    rw [← hh b, Prod.mk.eta]
    exact List.getElem_mem (hi b)
  have hmark (b : Bool) : RetainedBirthMark m cutoff 0 a b r (B b).length := by
    obtain ⟨s, hs, hs'⟩ := (hslot b).1
    have ht : s = t := Nat.succ.inj hs.symm
    subst s
    exact ⟨t, Nat.zero_le _, d, hd, hr, hs', B b, hb b, rfl⟩
  refine ⟨(r, (B false).length, (B true).length), hn, retainedSplitCode_eq_some_iff.mpr ?_⟩
  simpa only [List.nil_append, zero_add] using And.intro (hmark false) (hmark true)

/-- Uniformly good own-peel windows transfer convergence of both
birth masses to convergence of the two actual continuation masses. -/
theorem tendsto_siblingContinuation_masses_of_good_windows
    {m : ℕ → BMap} (hm : ∀ n, HasFiniteApproximants (m n))
    {l cutoff t : ℕ → ℕ} (hl : ∀ n, 0 < l n) {a : List Bool}
    {d : ∀ n, (m n).Dart} (hd : ∀ n, layerAlgorithm.next (m n) (layerAlgorithm.explore (m n) (t n)) = some (d n))
    (slot : ℕ → Bool → ℕ)
    (ha : ∀ n b, RetainedSplitSlot layerAlgorithm (cutoff n) a b (m n) (t n + 1) (slot n b))
    {b : ℝ} (hb : 0 < b) (hcut : Tendsto (fun n => (cutoff n : ℝ) / l n) atTop (𝓝 b))
    {x : Bool → ℝ} (hx : ∀ i, b < x i)
    (hmass : ∀ i, Tendsto (fun n => (daughterHalfPerim (m n) (t n + 1) (slot n i) 0 : ℝ) / l n)
      atTop (𝓝 (x i)))
    (hwin : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, ¬ DaughterWindowBad (m n) (t n + 1) (slot n i) (δ * l n)) :
    (∀ᶠ n in atTop, ∃ N k, SiblingContinuationStop (cutoff n) a (m n) N k) ∧
      Tendsto (fun n i => (siblingContinuationHalfPerim (m n) (cutoff n) a i : ℝ) / l n)
        atTop (𝓝 x) := by
  let e := min (b/2) ((min (x false) (x true) - b)/4)
  have he : 0 < e := lt_min (by positivity) (div_pos (sub_pos.mpr (lt_min (hx false) (hx true))) (by norm_num))
  have he₁ : e ≤ b/2 := min_le_left _ _
  have he₂ (i : Bool) : e ≤ (x i - b)/4 := by
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (sub_le_sub_right (by cases i; exact min_le_left _ _; exact min_le_right _ _) _) (by norm_num))
  have hmatch (δ : ℝ) (hδ : 0 < δ) (hδe : δ ≤ e) :
      ∀ᶠ n in atTop, (∃ N k, SiblingContinuationStop (cutoff n) a (m n) N k) ∧
        ∀ i, |((siblingContinuationHalfPerim (m n) (cutoff n) a i : ℝ) -
          daughterHalfPerim (m n) (t n + 1) (slot n i) 0)| < δ * l n := by
    have hc := (Metric.tendsto_atTop.mp hcut) δ hδ
    have hmass' (i : Bool) := (Metric.tendsto_atTop.mp (hmass i)) δ hδ
    filter_upwards [eventually_atTop.mpr hc, eventually_atTop.mpr (hmass' false),
      eventually_atTop.mpr (hmass' true), hwin δ hδ] with n hn h₀ h₁ hw
    have hδl : 0 < (l n : ℝ) := by exact_mod_cast hl n
    have hmc (i : Bool) :
        x i - δ < (daughterHalfPerim (m n) (t n+1) (slot n i) 0 : ℝ) / l n := by
      have hh : dist ((daughterHalfPerim (m n) (t n+1) (slot n i) 0 : ℝ) / l n) (x i) < δ := by
        cases i
        · exact h₀
        · exact h₁
      rw [Real.dist_eq] at hh
      have H := (abs_lt.mp hh).1
      linarith
    have hbnd : |(cutoff n : ℝ) / l n - b| < δ := by simpa only [Real.dist_eq] using hn
    have hbounds := abs_lt.mp hbnd
    have hδcut : δ ≤ (cutoff n : ℝ) / l n := by linarith
    have hsmall : δ * (l n : ℝ) ≤ (cutoff n : ℝ) + 1 := by
      have H := (le_div_iff₀ hδl).mp hδcut
      linarith
    have hgap (i : Bool) : (cutoff n : ℝ) + δ * l n ≤
        daughterHalfPerim (m n) (t n+1) (slot n i) 0 := by
      have hδi := hδe.trans (he₂ i)
      have hh := hmc i
      have hquot : (cutoff n : ℝ) / l n + δ ≤
          (daughterHalfPerim (m n) (t n+1) (slot n i) 0 : ℝ) / l n := by linarith
      have ht := mul_le_mul_of_nonneg_right hquot hδl.le
      rwa [add_mul, div_mul_cancel₀ _ hδl.ne', div_mul_cancel₀ _ hδl.ne'] at ht
    obtain ⟨N, k, hk, hJ⟩ := exists_siblingContinuationStop_of_good_windows_of_approximants
      (hm n) (hd n) (slot n) (ha n) hsmall hgap hw
    refine ⟨⟨N,k,hk⟩, fun i => ?_⟩
    obtain ⟨j, hj, hbound⟩ := hJ i
    rw [siblingContinuationHalfPerim_eq_of_stop hk j hj]
    exact hbound
  refine ⟨(hmatch e he le_rfl).mono fun _ h => h.1, tendsto_pi_nhds.mpr fun i => ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := min e (ε/2)
  have hδ : 0 < δ := lt_min he (by positivity)
  have hδε : δ ≤ ε/2 := min_le_right _ _
  apply eventually_atTop.mp
  filter_upwards [hmatch δ hδ (min_le_left _ _), eventually_atTop.mpr ((Metric.tendsto_atTop.mp (hmass i)) δ hδ)]
    with n hn hp
  have hl' : 0 < (l n : ℝ) := by exact_mod_cast hl n
  let p := (daughterHalfPerim (m n) (t n+1) (slot n i) 0 : ℝ) / l n
  have hnear : dist ((siblingContinuationHalfPerim (m n) (cutoff n) a i : ℝ) / l n) p < δ := by
    change dist ((siblingContinuationHalfPerim (m n) (cutoff n) a i : ℝ) / l n)
      ((daughterHalfPerim (m n) (t n+1) (slot n i) 0 : ℝ) / l n) < δ
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hl', div_lt_iff₀ hl']
    exact hn.2 i
  exact (dist_triangle _ p _).trans_lt ((add_lt_add hnear hp).trans_le (by linarith))

private theorem same_or_append_bit_of_labelCutoffDaughters {m : BMap} {cutoff : ℕ}
    {u : Option (List Bool)} {l : List (List m.Dart)} {c : List m.Dart} {v : List Bool}
    (h : (c, some v) ∈ labelCutoffDaughters cutoff u l) :
    u = some v ∨ ∃ w b, u = some w ∧ v = w ++ [b] := by
  cases l with
  | nil => simp [labelCutoffDaughters] at h
  | cons a l =>
    cases l with
    | nil =>
      by_cases ha : cutoff < a.length / 2
      · simp [labelCutoffDaughters, ha] at h
        exact Or.inl h.2.symm
      · simp [labelCutoffDaughters, ha] at h
    | cons b l =>
      cases l with
      | nil =>
        by_cases hab : cutoff < a.length / 2 ∧ cutoff < b.length / 2
        · cases u with
          | none => simp [labelCutoffDaughters, hab] at h
          | some w =>
            simp [labelCutoffDaughters, hab] at h
            rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr ⟨w, _, rfl, rfl⟩
        · simp only [labelCutoffDaughters, ite_eq_right hab, List.mem_cons,
            List.mem_nil_iff, or_false, Prod.mk.injEq] at h
          rcases h with ⟨_, h⟩ | ⟨_, h⟩
          all_goals
            split at h
            · exact Or.inl h.symm
            · contradiction
      | cons b₀ l =>
        simp only [labelCutoffDaughters, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨_, _, _, h⟩ := h
        split at h
        · exact Or.inl h
        · contradiction

/-- A nonempty addressed descendant witnesses the corresponding
ancestor split in the exploration history. -/
theorem exists_retainedSplitSlot_of_descendant {m : BMap} {cutoff n : ℕ}
    {a v : List Bool} {b : Bool} {c : List m.Dart}
    (h : (c, some v) ∈ retainedAddresses layerAlgorithm m cutoff n) (hp : a ++ [b] <+: v) :
    ∃ k i, RetainedSplitSlot layerAlgorithm cutoff a b m k i := by
  induction n generalizing c v with
  | zero =>
    simp only [retainedAddresses, List.mem_singleton, Prod.mk.injEq] at h
    split at h
    · have hnil := Option.some.inj h.2
      subst v
      have hh := hp.length_le
      simp at hh
    · simp at h
  | succ n ih =>
    cases hd : layerAlgorithm.next m (layerAlgorithm.explore m n) with
    | none => exact ih (by simpa only [retainedAddresses, hd] using h) hp
    | some d =>
      have hnext := h
      simp only [retainedAddresses, hd, List.mem_flatMap] at h
      obtain ⟨⟨c₀, o⟩, hc₀, hc⟩ := h
      by_cases hdc : d ∈ c₀
      · rw [ite_eq_left hdc] at hc
        rcases same_or_append_bit_of_labelCutoffDaughters hc with rfl | ⟨w, z, rfl, rfl⟩
        · exact ih hc₀ hp
        · by_cases hpre : a ++ [b] <+: w
          · exact ih hc₀ hpre
          · have hw : w <+: a ++ [b] :=
              (List.prefix_or_prefix_of_prefix (List.prefix_append _ [z]) hp).resolve_right hpre
            have hl : w.length = a.length := by
              have he := hp.length_le
              simp only [List.length_append, List.length_singleton] at he
              have hw' : w.length < (a ++ [b]).length := by
                refine lt_of_le_of_ne hw.length_le fun he' => ?_
                exact hpre (hw.eq_of_length he' ▸ List.prefix_refl _)
              simp only [List.length_append, List.length_singleton] at hw'
              omega
            have hwa : w = a := by
              rcases List.prefix_or_prefix_of_prefix hw (List.prefix_append a [b]) with H | H
              · exact H.eq_of_length hl
              · exact (H.eq_of_length hl.symm).symm
            subst w
            have heq : a ++ [b] = a ++ [z] := hp.eq_of_length (by simp)
            have hn : (c, some (a ++ [b])) ∈ retainedAddresses layerAlgorithm m cutoff (n+1) :=
              heq.symm ▸ hnext
            obtain ⟨j, hj⟩ := List.mem_iff_get.mp hn
            have hj' : (retainedAddresses layerAlgorithm m cutoff (n+1))[j.val].2 = some (a ++ [b]) :=
              congrArg Prod.snd hj
            exact ⟨n+1, j.val, ⟨n, rfl, c₀, hc₀⟩, retainedSlotAddress_of_getElem j.isLt hj'⟩
      · rw [ite_eq_right hdc, List.mem_singleton] at hc
        cases hc
        exact ih hc₀ hp

/-- If the corresponding retained split never occurs, the entire
descendant readout at this child address is the zero row, including its
birth marks. -/
theorem retainedMarkedReadout_eq_zero_of_no_split {m : BMap} {l cutoff : ℕ}
    {a : List Bool} {b : Bool}
    (h : ¬∃ k i, RetainedSplitSlot layerAlgorithm cutoff a b m k i) :
    retainedMarkedReadout l cutoff 0 0 (a ++ [b]) m = (0, fun _ _ _ _ => false) := by
  have hn {n : ℕ} {v : List Bool} {c : List m.Dart} :
      (c, some ((a ++ [b]) ++ v)) ∉ retainedAddresses layerAlgorithm m cutoff n :=
    fun hw => h (exists_retainedSplitSlot_of_descendant hw (List.prefix_append _ _))
  apply Prod.ext
  · funext r v
    simp only [retainedMarkedReadout, zero_add, Pi.zero_apply]
    by_cases hr : ∃ n, FirstSettled m r n
    · obtain ⟨n, hr⟩ := hr
      rw [retainedLabelAt_of_firstSettled hr]
      refine dite_eq_right fun ⟨i, hi⟩ => ?_
      have he : ((retainedAddresses layerAlgorithm m cutoff n)[i.val].1, some ((a ++ [b]) ++ v)) ∈
          retainedAddresses layerAlgorithm m cutoff n := by
        rw [← hi, Prod.mk.eta]
        exact List.getElem_mem i.isLt
      exact hn he
    · rw [retainedLabelAt, dite_eq_right hr]
  · funext v i r p
    simp only [retainedMarkedReadout, zero_add]
    apply decide_eq_false
    rintro ⟨n, _, d, _, _, ⟨c, hc⟩, _⟩
    exact hn hc

/-- The selected sibling approximation differs from the true row only
when a retained child has been born but no continuation code was found. -/
theorem sibling_row_eq_of_code_or_no_split {W A : Type*} {m : W → BMap} {l cutoff : ℕ}
    {a : List Bool} (H : W → Unit ⊕ A) (u : W)
    (h : H u ≠ Sum.inl () ∨ ∀ b, ¬∃ k i, RetainedSplitSlot layerAlgorithm cutoff a b (m u) k i) :
    (fun b => if H u = Sum.inl () then ((0, fun _ _ _ _ => false) : RetainedMarkedReadout)
      else retainedMarkedReadout l cutoff 0 0 (a ++ [b]) (m u)) =
      fun b => retainedMarkedReadout l cutoff 0 0 (a ++ [b]) (m u) := by
  funext b
  rcases h with h | h
  · rw [ite_eq_right h]
  · rw [retainedMarkedReadout_eq_zero_of_no_split (h b), ite_self]

/-- On one coupled seed, eventual equality of the raw sibling rows
controls every path test and every mark test derived from those rows. -/
theorem tendsto_sibling_readout_errors_of_ae_eventual_eq {W E M : Type*}
    [MeasurableSpace W] [PseudoMetricSpace E] [PseudoMetricSpace M]
    {μ : Measure W} [IsFiniteMeasure μ]
    {A B : ℕ → W → Bool → RetainedMarkedReadout}
    (hA : ∀ n, AEMeasurable (A n) μ) (hB : ∀ n, AEMeasurable (B n) μ)
    (h : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, A n w = B n w)
    (path : ℕ → (Bool → RetainedMarkedReadout) → ℝ≥0 → E)
    (mark : ℕ → (Bool → RetainedMarkedReadout) → M) :
    (∀ T ε, 0 < ε → Tendsto (fun n => μ {w | ∃ t ≤ T,
      ε < dist (path n (A n w) t) (path n (B n w) t)}) atTop (𝓝 0)) ∧
    (∀ ε, 0 < ε → Tendsto (fun n => μ {w |
      ε < dist (mark n (A n w)) (mark n (B n w))}) atTop (𝓝 0)) := by
  let A' (n : ℕ) := (hA n).mk (A n)
  let B' (n : ℕ) := (hB n).mk (B n)
  let S (n : ℕ) := {w | A' n w ≠ B' n w}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    let P (b : Bool) (r : ℕ) (v : List Bool) := {w | (A' n w b).1 r v = (B' n w b).1 r v}
    let Q (b : Bool) (v : List Bool) (i : Bool) (r p : ℕ) := {w |
      (A' n w b).2 v i r p = (B' n w b).2 v i r p}
    have hP (b : Bool) (r : ℕ) (v : List Bool) : MeasurableSet (P b r v) := by
      exact measurableSet_eq_fun
        (((((hA n).measurable_mk.eval (a := b)).fst).eval (a := r)).eval (a := v))
        (((((hB n).measurable_mk.eval (a := b)).fst).eval (a := r)).eval (a := v))
    have hQ (b : Bool) (v : List Bool) (i : Bool) (r p : ℕ) : MeasurableSet (Q b v i r p) := by
      exact measurableSet_eq_fun
        (((((((hA n).measurable_mk.eval (a := b)).snd).eval (a := v)).eval (a := i)).eval (a := r)).eval (a := p))
        (((((((hB n).measurable_mk.eval (a := b)).snd).eval (a := v)).eval (a := i)).eval (a := r)).eval (a := p))
    have he : S n = (⋂ b : Bool, (⋂ r, ⋂ v, P b r v) ∩ (⋂ v, ⋂ i, ⋂ r, ⋂ p, Q b v i r p))ᶜ := by
      ext w
      simp only [S, P, Q, mem_compl_iff, mem_iInter, mem_inter_iff, mem_ofPred_eq, ne_eq]
      apply not_congr
      constructor
      · rintro he b
        rw [he]
        exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
      · intro he
        funext b
        exact Prod.ext (funext fun r => funext fun v => (he b).1 r v)
          (funext fun v => funext fun i => funext fun r => funext fun p => (he b).2 v i r p)
    rw [he]
    exact (MeasurableSet.iInter fun b =>
      (MeasurableSet.iInter fun r => MeasurableSet.iInter (hP b r)).inter
        (MeasurableSet.iInter fun v => MeasurableSet.iInter fun i =>
          MeasurableSet.iInter fun r => MeasurableSet.iInter (hQ b v i r))).compl
  have heq : ∀ᵐ w ∂μ, ∀ n, A n w = A' n w ∧ B n w = B' n w :=
    ae_all_iff.mpr fun n => ((hA n).ae_eq_mk).and (hB n).ae_eq_mk
  have hS' : Tendsto (fun n => μ (S n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hS
    filter_upwards [h, heq] with w hw he
    filter_upwards [hw] with n hn
    simp [S, ← (he n).1, ← (he n).2, hn]
  have hfail : Tendsto (fun n => μ {w | A n w ≠ B n w}) atTop (𝓝 0) := by
    have hh (n : ℕ) : μ {w | A n w ≠ B n w} = μ (S n) :=
      measure_congr (heq.mono fun w hw => by simp [S, ← (hw n).1, ← (hw n).2])
    simpa only [hh] using hS'
  constructor
  · intro T ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
      (fun _ => bot_le) (fun n => measure_mono fun w hw he => ?_)
    obtain ⟨t, _, ht⟩ := hw
    rw [he, dist_self] at ht
    exact hε.not_ge ht.le
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
      (fun _ => bot_le) (fun n => measure_mono fun w hw he => ?_)
    change ε < dist (mark n (A n w)) (mark n (B n w)) at hw
    rw [he, dist_self] at hw
    exact hε.not_ge hw.le

/-- The two coupled restart paths, in their own units, can be
joined to the stopped parent in the actual successor address space.
The restart perimeters may be the ones selected from the coupled maps. -/
theorem j1Tendsto_sibling_restart_in_ambient_units (D : ℕ)
    {f : Bool → ℕ → ℝ≥0 → cutoffAddresses D → ℝ}
    {g : Bool → ℝ≥0 → cutoffAddresses D → ℝ}
    (hg : ∀ b, IsCadlag (g b)) (h : ∀ b, J1Tendsto (f b) (g b))
    {l : ℕ → ℕ} {p : ℕ → Bool → ℕ} {x : Bool → ℝ} {θ : ℝ}
    (hx : ∀ b, 0 < x b)
    (hsize : Tendsto (fun n b => (p n b : ℝ) / l n) atTop (𝓝 x))
    {P : ℕ → Path} {Q : Path} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {clock : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => clock n t) id atTop)
    (hp : ∀ T, TendstoUniformlyOn (fun n t => P n (clock n t)) Q atTop (Iic T))
    {a : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (ha : Tendsto a atTop (𝓝 s))
    (hactivation : ∀ᶠ n in atTop, clock n s = a n) :
    let F (b : Bool) (n : ℕ) (t : ℝ≥0) := ((p n b : ℝ) / l n) •
      f b n (Real.toNNReal (((l n : ℝ) ^ (θ - 1)) / ((p n b : ℝ) ^ (θ - 1))) * t)
    let G (b : Bool) (t : ℝ≥0) := x b • g b (Real.toNNReal (x b ^ (1 - θ)) * t)
    (∀ b i n, IsCadlag (fun t => F b n t i)) →
    (∀ b i, IsCadlag (fun t => G b t i)) →
    (∀ b b' (i j : cutoffAddresses D) t, b ≠ b' → t ≠ s →
      drop (fun r => fromBirthPath s (G b) r i) t = 0 ∨
        drop (fun r => fromBirthPath s (G b') r j) t = 0) →
    (∀ b (i : cutoffAddresses D) t, t ≠ s →
      drop Q t = 0 ∨ drop (fun r => fromBirthPath s (G b) r i) t = 0) →
    let Y (n : ℕ) (t : ℝ≥0) (i : cutoffAddresses (D+1)) :=
      match cutoffAddresses_succ_equiv D i with
      | none => P n t
      | some (b, j) => fromBirthPath (a n) (F b n) t j
    let Z (t : ℝ≥0) (i : cutoffAddresses (D+1)) :=
      match cutoffAddresses_succ_equiv D i with
      | none => Q t
      | some (b, j) => fromBirthPath s (G b) t j
    J1Tendsto Y Z := by
  intro F G hF hG hsep hpar Y Z
  have hh (b : Bool) : J1Tendsto (F b) (G b) :=
    j1Tendsto_restart_family_parent_units (θ := θ) (h b) (hg b) (hx b) (tendsto_pi_nhds.mp hsize b)
  apply j1Tendsto_cutoffAddresses_succ_of_restarts D hF hG hh hP hQ hc hp hs ha hactivation hsep hpar
  · intro n t i
    dsimp only [Y]
    rw [Equiv.apply_symm_apply]
    rfl
  · intro t i
    dsimp only [Z]
    rw [Equiv.apply_symm_apply]
    rfl

end GrowthFragmentationMartingales.T68W
