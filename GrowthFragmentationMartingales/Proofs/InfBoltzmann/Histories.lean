/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.ExplorationLimits
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteMixedFillings

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

/-- All completions of the history observed in a representative finite map. -/
@[expose] def historyEvent (A : EdgePeelingAlgorithm) (n : ℕ) {ℓ : ℕ} (x : allMapClasses ℓ) : Set BMap :=
  {u | (A.explore (Quotient.out x.val) n).Same (A.explore u n)}

/-- The distinct events at a fixed exploration time with finite representatives. -/
abbrev History (A : EdgePeelingAlgorithm) (n ℓ : ℕ) :=
  range (historyEvent A n (ℓ := ℓ))

instance history_countable (A : EdgePeelingAlgorithm) (n ℓ : ℕ) : Countable (History A n ℓ) := by
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  exact (countable_range _).to_subtype

theorem measurableSet_history (A : EdgePeelingAlgorithm) (n ℓ : ℕ) (e : History A n ℓ) :
    MeasurableSet e.val := by
  obtain ⟨x, hx⟩ := e.property
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A (Quotient.out x.val) n
  rw [← hx]
  exact measurableSet_of_ball_invariant r hr

/-- Distinct histories cannot be observations of the same map. -/
theorem history_pairwise_disjoint (A : EdgePeelingAlgorithm) (n ℓ : ℕ) :
    Pairwise (fun e f : History A n ℓ => Disjoint e.val f.val) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  intro u heu hfu
  obtain ⟨x, hx⟩ := e.property
  obtain ⟨y, hy⟩ := f.property
  rw [← hx] at heu
  rw [← hy] at hfu
  have valid (m : BMap) : Valid (A.explore m n) :=
    valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n)
  have exy := same_trans (valid _) heu (same_symm (valid _) (valid _) hfu)
  have eyx := same_symm (valid _) (valid _) exy
  apply hef
  apply Subtype.ext
  rw [← hx, ← hy]
  ext v
  exact ⟨same_trans (valid _) eyx, same_trans (valid _) exy⟩

/-- The state at any earlier time is determined by the final state of a
deterministic exploration. -/
theorem explore_same_prefix (A : EdgePeelingAlgorithm) {m u : BMap} [Finite m.Dart]
    {k n : ℕ} (hkn : k ≤ n) (h : (A.explore m n).Same (A.explore u n)) :
    (A.explore m k).Same (A.explore u k) := by
  obtain ⟨f, hf⟩ := h
  have H := sideEmbedding_of_isIso hf
  have hfaces : Monotone fun j => (A.explore m j).faces := by
    refine monotone_nat_of_le_succ (fun j => ?_)
    rw [EdgePeelingAlgorithm.explore]
    split
    · exact fun _ hx => Or.inr hx
    · exact le_rfl
  have hfront := frontier_of_reachable (perimeter_pos m) (explore_reachable A m k)
  have he := replay_image A (perimeter_pos m) H k hkn
  exact ⟨f, he.symm ▸ H.image_iso (hfaces hkn)
    (explore_isGlued_mono (perimeter_pos m) A hkn) hfront⟩

/-- Truncating a history by one step, using any finite representative. -/
@[expose] noncomputable def historyParent (A : EdgePeelingAlgorithm) (n ℓ : ℕ) :
    History A (n + 1) ℓ → History A n ℓ :=
  fun e => ⟨historyEvent A n (Classical.choose e.property), mem_range_self _⟩

theorem history_subset_parent (A : EdgePeelingAlgorithm) (n ℓ : ℕ) (e : History A (n + 1) ℓ) :
    e.val ⊆ (historyParent A n ℓ e).val := by
  intro u hu
  let x := Classical.choose e.property
  have hx : historyEvent A (n + 1) x = e.val := Classical.choose_spec e.property
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  rw [← hx] at hu
  exact explore_same_prefix A (Nat.le_succ n) hu

/-- A finite map of the given perimeter determines a history event. -/
@[expose] noncomputable def finiteHistory (A : EdgePeelingAlgorithm) (n : ℕ)
    (m : BMap) [Finite m.Dart] {ℓ : ℕ} (hm : m.perimeter = 2 * ℓ) :
    History A n ℓ := by
  refine ⟨{v | (A.explore m n).Same (A.explore v n)}, ?_⟩
  let x : allMapClasses ℓ :=
    ⟨Quotient.mk BMap.isoSetoid m, mem_iUnion.mpr ⟨Nat.card m.Vertex, m,
      ⟨inferInstance, hm, rfl⟩, rfl⟩⟩
  have he : (Quotient.out x.val).Iso m :=
    Quotient.exact (Quotient.out_eq (Quotient.mk BMap.isoSetoid m))
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  have hs := explore_same_of_finiteIso A he n
  have hv (u : BMap) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  exact ⟨x, Set.ext fun _ => ⟨same_trans (hv _)
    (same_symm (hv _) (hv _) hs), same_trans (hv _) hs⟩⟩

@[simp] theorem finiteHistory_val (A : EdgePeelingAlgorithm) (n : ℕ)
    (m : BMap) [Finite m.Dart] {ℓ : ℕ} (hm : m.perimeter = 2 * ℓ) :
    (finiteHistory A n m hm).val = {v | (A.explore m n).Same (A.explore v n)} := rfl

theorem finiteHistory_eq_of_same (A : EdgePeelingAlgorithm) (n : ℕ)
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {ℓ : ℕ}
    (hm : m.perimeter = 2 * ℓ) (hu : u.perimeter = 2 * ℓ)
    (h : (A.explore m n).Same (A.explore u n)) :
    finiteHistory A n m hm = finiteHistory A n u hu := by
  apply Subtype.ext
  have hv (v : BMap) := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v n)
  ext v
  exact ⟨same_trans (hv _) (same_symm (hv _) (hv _) h), same_trans (hv _) h⟩

@[simp] theorem historyParent_finiteHistory (A : EdgePeelingAlgorithm) (n : ℕ)
    (m : BMap) [Finite m.Dart] {ℓ : ℕ} (hm : m.perimeter = 2 * ℓ) :
    historyParent A n ℓ (finiteHistory A (n + 1) m hm) = finiteHistory A n m hm := by
  apply Subtype.ext
  let e := finiteHistory A (n + 1) m hm
  let x := Classical.choose e.property
  have hx : historyEvent A (n + 1) x = e.val := Classical.choose_spec e.property
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  have hs : (A.explore (Quotient.out x.val) (n + 1)).Same (A.explore m (n + 1)) := by
    change m ∈ historyEvent A (n + 1) x
    rw [hx, finiteHistory_val]
    exact same_refl _
  have hs' := explore_same_prefix A (Nat.le_succ n) hs
  have hv (v : BMap) := valid_of_edgeReachable (perimeter_pos v) (explore_reachable A v n)
  ext v
  exact ⟨same_trans (hv _) (same_symm (hv _) (hv _) hs'), same_trans (hv _) hs'⟩

private theorem boltzmannSized_univ_eq_div (q : ℕ → ℝ≥0) (ℓ N : ℕ) :
    boltzmannSized q ℓ N univ = partW q ℓ N / partW q ℓ N := by
  rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N (S := univ) (by intro u v hu huv; simp)]
  exact congrArg (· / partW q ℓ N)
    ((Equiv.Set.univ (mapClasses ℓ N)).tsum_eq (fun x => (Quotient.out x.val).weight q))

/-- The finite size-conditioned experiments are probability measures at
all sufficiently large sizes. -/
theorem eventually_boltzmannSized_probability {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∀ᶠ N in atTop, IsProbabilityMeasure (boltzmannSized q ℓ N) := by
  filter_upwards [partW_eventually_pos hq hℓ] with N hN
  exact ⟨(boltzmannSized_univ_eq_div q ℓ N).trans (ENNReal.div_self hN.ne' (partW_ne_top hq hℓ N))⟩

/-- The countable exploration events exhaust the mass of each finite
size-conditioned experiment. -/
theorem tsum_boltzmannSized_history (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0) (n ℓ N : ℕ) :
    (∑' e : History A n ℓ, boltzmannSized q ℓ N e.val) = boltzmannSized q ℓ N univ := by
  rw [← measure_iUnion (history_pairwise_disjoint A n ℓ) (measurableSet_history A n ℓ)]
  let S := ⋃ e : History A n ℓ, e.val
  have hS : MeasurableSet S := MeasurableSet.iUnion (measurableSet_history A n ℓ)
  rw [boltzmannSized, Measure.sum_apply _ hS, Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro x
  let y := sizedToAll ℓ N x
  let e : History A n ℓ := ⟨historyEvent A n y, mem_range_self y⟩
  have hy : Quotient.out x.val ∈ S := mem_iUnion.mpr ⟨e, same_refl _⟩
  rw [Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply_of_mem hy,
    Measure.dirac_apply_of_mem (mem_univ _)]

/-- A parent event splits into its successor events on the support of
every finite size-conditioned experiment. -/
theorem boltzmannSized_history_children (A : EdgePeelingAlgorithm) (q : ℕ → ℝ≥0)
    (n ℓ N : ℕ) (e : History A n ℓ) :
    boltzmannSized q ℓ N e.val =
      ∑' f : {f : History A (n + 1) ℓ // historyParent A n ℓ f = e},
        boltzmannSized q ℓ N f.val.val := by
  let F := {f : History A (n + 1) ℓ | historyParent A n ℓ f = e}
  let S := ⋃ f : F, f.val.val
  have hd : Pairwise fun i j : F => Disjoint i.val.val j.val.val :=
    fun i j hij => history_pairwise_disjoint A (n + 1) ℓ (fun h => hij (Subtype.ext h))
  have hm (f : F) : MeasurableSet f.val.val := measurableSet_history A (n + 1) ℓ f.val
  change boltzmannSized q ℓ N e.val = ∑' f : F, boltzmannSized q ℓ N f.val.val
  rw [← measure_iUnion hd hm]
  change boltzmannSized q ℓ N e.val = boltzmannSized q ℓ N S
  rw [boltzmannSized, Measure.sum_apply _ (measurableSet_history A n ℓ e),
    Measure.sum_apply _ (MeasurableSet.iUnion hm)]
  apply tsum_congr
  intro x
  let f : History A (n + 1) ℓ :=
    ⟨historyEvent A (n + 1) (sizedToAll ℓ N x), mem_range_self _⟩
  let u := Quotient.out x.val
  have hu : u ∈ f.val := same_refl _
  have he : u ∈ e.val ↔ u ∈ S := by
    constructor
    · intro h
      have hp : historyParent A n ℓ f = e := by
        by_contra hn
        exact Set.disjoint_left.mp (history_pairwise_disjoint A n ℓ hn)
          (history_subset_parent A n ℓ f hu) h
      exact mem_iUnion.mpr ⟨⟨f, hp⟩, hu⟩
    · intro h
      obtain ⟨g, hg⟩ := mem_iUnion.mp h
      exact g.property ▸ history_subset_parent A n ℓ g.val hg
  rw [Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_history A n ℓ e),
    Measure.dirac_apply' _ (MeasurableSet.iUnion hm)]
  change _ * e.val.indicator (fun _ => (1 : ℝ≥0∞)) u =
    _ * S.indicator (fun _ => (1 : ℝ≥0∞)) u
  by_cases h : u ∈ e.val
  · rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun hs => h (he.mpr hs))]

/-- At every exploration time each history has a finite size-conditioned
limit, given by the convolution with one large filling. -/
theorem exists_history_limits {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n ℓ : ℕ) :
    ∃ p : History A n ℓ → ℝ≥0∞, ∀ e,
      Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (p e)) := by
  classical
  have h (e : History A n ℓ) : ∃ t,
      Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 t) := by
    obtain ⟨x, hx⟩ := e.property
    obtain ⟨N, hN⟩ := mem_iUnion.mp x.property
    let y : mapClasses ℓ N := ⟨x.val, hN⟩
    obtain ⟨hfin, hp, _⟩ := P61.mapClass_out_constraints y
    let : Finite (Quotient.out x.val).Dart := hfin
    rw [← hx]
    exact ⟨_, tendsto_sized_exploration hq A n ℓ hp⟩
  exact ⟨fun e => Classical.choose (h e), fun e => Classical.choose_spec (h e)⟩

/-- Tightness of the finite experiments on a fixed countable history
partition is sufficient for its limiting masses to sum to one. -/
theorem history_limits_normalized_of_finite_coverage
    {q : ℕ → ℝ≥0} {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (p : History A n ℓ → ℝ≥0∞)
    (hlim : ∀ e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (p e)))
    (hcover : ∀ a : ℝ≥0∞, a < 1 → ∃ F : Finset (History A n ℓ), ∀ᶠ N in atTop,
      a ≤ ∑ e ∈ F, boltzmannSized q ℓ N e.val) :
    ∑' e, p e = 1 := by
  have ht (F : Finset (History A n ℓ)) : Tendsto (fun N => ∑ e ∈ F, boltzmannSized q ℓ N e.val)
      atTop (𝓝 (∑ e ∈ F, p e)) :=
    tendsto_finsetSum F (fun e _ => hlim e)
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    exact le_of_tendsto' (ht F) (fun N => (ENNReal.sum_le_tsum F).trans
      ((tsum_boltzmannSized_history A q n ℓ N).trans_le (boltzmannSized_univ_le_one q ℓ N)))
  · apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    obtain ⟨F, hF⟩ := hcover a ha
    exact (ge_of_tendsto (ht F) hF).trans (ENNReal.sum_le_tsum F)

/-- If no mass is lost at the finer level, its limiting masses aggregate
to the coarser limiting masses. -/
theorem history_limits_compatible {q : ℕ → ℝ≥0} {A : EdgePeelingAlgorithm} {n ℓ : ℕ}
    (p : History A n ℓ → ℝ≥0∞) (p' : History A (n + 1) ℓ → ℝ≥0∞)
    (hp' : ∑' f, p' f = 1)
    (hlim : ∀ e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (p e)))
    (hlim' : ∀ f, Tendsto (fun N => boltzmannSized q ℓ N f.val) atTop (𝓝 (p' f))) :
    ∀ e, p e = ∑' f : {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}, p' f.val := by
  intro e
  let F := {f : History A (n + 1) ℓ | historyParent A n ℓ f = e}
  have hsum (N : ℕ) : (∑' f : History A (n + 1) ℓ, boltzmannSized q ℓ N f.val) ≤ 1 :=
    (tsum_boltzmannSized_history A q (n + 1) ℓ N).trans_le (boltzmannSized_univ_le_one q ℓ N)
  have hc := UIPT.tendsto_tsum_indicator_of_tendsto
    (fun N (f : History A (n + 1) ℓ) => boltzmannSized q ℓ N f.val) p' hsum hp' hlim' F
  rw [← tsum_subtype F p'] at hc
  apply tendsto_nhds_unique (hlim e)
  apply hc.congr
  intro N
  rw [← tsum_subtype F]
  exact (boltzmannSized_history_children A q n ℓ N e).symm

/-- The initial history has limiting mass one at each positive perimeter. -/
theorem tendsto_initial_history {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (e : History A 0 ℓ) :
    Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 1) := by
  obtain ⟨x, hx⟩ := e.property
  obtain ⟨N, hN⟩ := mem_iUnion.mp x.property
  let y : mapClasses ℓ N := ⟨x.val, hN⟩
  let m := Quotient.out x.val
  obtain ⟨hfin, hp, _⟩ := P61.mapClass_out_constraints y
  let : Finite m.Dart := hfin
  have hp' : m.perimeter = 2 * ℓ := hp
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  have hw : tildeWeight q (WithHoles.start m.toRootedMap) = 1 := by
    simp [tildeWeight, WithHoles.start]
  have hc : hUp ℓ * γ ^ (-(ℓ : ℤ)) ≠ 0 :=
    (mul_pos (hUp_pos hℓ) (zpow_pos hq.2.2.1 _)).ne'
  have ht := tendsto_sized_exploration hq A 0 ℓ hp'
  change Tendsto (fun N => boltzmannSized q ℓ N (historyEvent A 0 x)) atTop
    (𝓝 (ENNReal.ofReal ((tildeWeight q (WithHoles.start m.toRootedMap)).toReal *
      ∑ i : Fin 1, (hUp (m.boundary.length / 2) * γ ^ (-((m.boundary.length / 2 : ℕ) : ℤ)) /
        (hUp ℓ * γ ^ (-(ℓ : ℤ)))) *
        (∏ j : Fin 1, if j = i then 1 else partWfull q (m.boundary.length / 2)).toReal))) at ht
  have hlen : m.boundary.length / 2 = ℓ := by rw [length_boundary, hp']; omega
  have hprod (i : Fin 1) : (∏ j : Fin 1, if j = i then 1 else partWfull q ℓ) = 1 := by
    rw [Fin.prod_univ_one, ite_eq_left (Subsingleton.elim 0 i)]
  rw [hw, hlen, ENNReal.toReal_one, one_mul, div_self hc] at ht
  simp only [hprod, ENNReal.toReal_one, mul_one, Fin.sum_univ_one, ENNReal.ofReal_one] at ht
  rwa [← hx]

/-- At time zero the limits sum to one. -/
theorem initial_history_normalized {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∑' _ : History A 0 ℓ, (1 : ℝ≥0∞)) = 1 := by
  classical
  have hex : Nonempty (allMapClasses ℓ) := by
    by_contra hn
    have : IsEmpty (allMapClasses ℓ) := not_nonempty_iff.mp hn
    have hp := partWfull_pos hq hℓ
    rw [partWfull_eq_tsum q hℓ, tsum_empty] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨x⟩ := hex
  let e : History A 0 ℓ := ⟨historyEvent A 0 x, mem_range_self _⟩
  apply history_limits_normalized_of_finite_coverage (q := q) (fun _ => 1)
    (tendsto_initial_history hq A)
  intro a ha
  refine ⟨{e}, ?_⟩
  filter_upwards [(tendsto_initial_history hq A e).eventually_const_lt ha] with N hN
  simpa only [Finset.sum_singleton] using hN.le

/-- Tightness of the successor distribution of each fixed parent suffices
to propagate normalization by one step. The tightness estimate concerns
unnormalized joint masses, so it also applies to null parents. -/
theorem history_normalization_step {q : ℕ → ℝ≥0} {A : EdgePeelingAlgorithm} {n ℓ : ℕ}
    (p : History A n ℓ → ℝ≥0∞) (p' : History A (n + 1) ℓ → ℝ≥0∞)
    (hp : ∑' e, p e = 1)
    (hlim : ∀ e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (p e)))
    (hlim' : ∀ f, Tendsto (fun N => boltzmannSized q ℓ N f.val) atTop (𝓝 (p' f)))
    (hcover : ∀ (e : History A n ℓ) (ε : ℝ≥0), 0 < ε →
      ∃ F : Finset {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}, ∀ᶠ N in atTop,
        boltzmannSized q ℓ N e.val ≤ (∑ f ∈ F, boltzmannSized q ℓ N f.val.val) + ε) :
    ∑' f, p' f = 1 := by
  have he (e : History A n ℓ) :
      p e = ∑' f : {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}, p' f.val := by
    let T := {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}
    have ht (F : Finset T) :
        Tendsto (fun N => ∑ f ∈ F, boltzmannSized q ℓ N f.val.val) atTop
          (𝓝 (∑ f ∈ F, p' f.val)) := tendsto_finsetSum F (fun f _ => hlim' f.val)
    apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      obtain ⟨F, hF⟩ := hcover e ε hε
      exact (le_of_tendsto_of_tendsto (hlim e) ((ht F).add tendsto_const_nhds) hF).trans
        (add_le_add_left (ENNReal.sum_le_tsum F) _)
    · rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro F
      apply le_of_tendsto_of_tendsto (ht F) (hlim e)
      exact Eventually.of_forall fun N => (ENNReal.sum_le_tsum F).trans
        (boltzmannSized_history_children A q n ℓ N e).symm.le
  let E : (Σ e : History A n ℓ,
      {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}) ≃ History A (n + 1) ℓ :=
    Equiv.sigmaFiberEquiv (historyParent A n ℓ)
  rw [← E.tsum_eq, ENNReal.tsum_sigma']
  change (∑' e, ∑' f : {f : History A (n + 1) ℓ // historyParent A n ℓ f = e}, p' f.val) = 1
  simp_rw [← he]
  exact hp

end GrowthFragmentationMartingales.InfBoltzmann
