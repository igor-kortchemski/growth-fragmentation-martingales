/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SettledLayer
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Histories
public import PlanarMapsGrowthFragmentations.Paths.LawWeak
public import PlanarMapsGrowthFragmentations.Paths.ClockFloor
public import GrowthFragmentationMartingales.Proofs.T68.MarkedStoppedHistory

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- Distinct first-settled history cylinders, with their stopping indices. -/
abbrev SettledHistory (ℓ r : ℕ) :=
  {a : (Σ n : ℕ, InfBoltzmann.History layerAlgorithm n ℓ) //
    ∀ m ∈ a.2.val, FirstSettled m r a.1}

instance (ℓ r : ℕ) : Countable (SettledHistory ℓ r) :=
  by unfold SettledHistory; infer_instance

/-- The event of a specified first-settled history. -/
@[expose] def SettledHistory.event {ℓ r : ℕ} (a : SettledHistory ℓ r) : Set BMap := a.val.2.val

theorem SettledHistory.measurableSet_event {ℓ r : ℕ} (a : SettledHistory ℓ r) :
    MeasurableSet a.event :=
  InfBoltzmann.measurableSet_history _ _ _ a.val.2

theorem settledHistory_pairwise_disjoint (ℓ r : ℕ) :
    Pairwise (fun a b : SettledHistory ℓ r => Disjoint a.event b.event) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun m hm hn => hab ?_
  have h := firstSettled_unique (a.property m hm) (b.property m hn)
  obtain ⟨⟨n, x⟩, hx⟩ := a
  obtain ⟨⟨k, y⟩, hy⟩ := b
  change n = k at h
  subst k
  have he : x = y := by
    by_contra hne
    exact Set.disjoint_left.mp (InfBoltzmann.history_pairwise_disjoint layerAlgorithm n ℓ hne) hm hn
  subst y
  rfl

theorem exists_mem_settledHistory {m : BMap} {ℓ : ℕ} (hm : HasFiniteApproximants m)
    (hp : m.perimeter = 2 * ℓ) (r : ℕ) :
    ∃ a : SettledHistory ℓ r, m ∈ a.event := by
  obtain ⟨n, hn⟩ := exists_firstSettled m hm r
  obtain ⟨x, hx⟩ := P66.exists_perimeter_class_explore_same layerAlgorithm m hm hp n
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  have hF := (firstSettled_iff_of_same hx).mpr hn
  exact ⟨⟨⟨n, ⟨_, mem_range_self x⟩⟩, fun u hu => (firstSettled_iff_of_same hu).mp hF⟩, hx⟩

theorem frontier_rank_same {m u : BMap} {n : ℕ} {p : ℝ} (ℓ : ℕ)
    (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    rankFamily p (fun i : Fin (layerAlgorithm.explore m n).holes.length =>
      ((layerAlgorithm.explore m n).holes[i.val].length : ℝ) / 2 / ℓ) =
    rankFamily p (fun i : Fin (layerAlgorithm.explore u n).holes.length =>
      ((layerAlgorithm.explore u n).holes[i].length : ℝ) / 2 / ℓ) := by
  obtain ⟨f, hf⟩ := h
  let e := layerAlgorithm.explore m n
  let s := layerAlgorithm.explore u n
  let g : Fin e.holes.length ≃ Fin s.holes.length := finCongr (by simp [e, s, hf.holes])
  rw [← rankFamily_reindex g]
  congr 1
  funext i
  have he : s.holes[(g i).val]? = some (e.holes[i.val].map (across f)) := by
    have hi : (g i).val = i.val := rfl
    simp only [s, hi, hf.holes, e, List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some]
  rw [List.getElem?_eq_getElem (g i).isLt] at he
  have hl := congrArg List.length (Option.some.inj he)
  change (e.holes[i.val].length : ℝ) / 2 / ℓ = (s.holes[(g i).val].length : ℝ) / 2 / ℓ
  simpa only [List.length_map] using congrArg (fun k : ℕ => (k : ℝ) / 2 / ℓ) hl.symm

/-- The ordered holes at the first settled history enumerate exactly
the cycles of the dual ball, preserving their dart counts. -/
theorem firstSettled_cycles_equiv {m : BMap} (hm : HasFiniteApproximants m)
    {r n : ℕ} (hn : FirstSettled m r n) :
    ∃ G : Fin (layerAlgorithm.explore m n).holes.length ≃ dualBallCycles m.toRootedMap r,
      ∀ i, (G i).val = {d | d ∈ (layerAlgorithm.explore m n).holes[i]} ∧
        (G i).val.ncard = (layerAlgorithm.explore m n).holes[i].length := by
  obtain ⟨v, hv, f, hf⟩ := exists_finite_explore_same layerAlgorithm m hm n
  let : Finite v.Dart := hv
  let e := layerAlgorithm.explore m n
  let F : Frontier e := frontier_of_same hf
    (frontier_of_reachable (perimeter_pos v) (explore_reachable layerAlgorithm v n))
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (frontier_chain_of_reachable (explore_reachable layerAlgorithm v n))
  have hcy := firstSettled_cycles m hm hn
  let g (i : Fin e.holes.length) : dualBallCycles m.toRootedMap r :=
    ⟨{d | d ∈ e.holes[i]}, by rw [hcy]; exact ⟨_, List.getElem_mem i.isLt, rfl⟩⟩
  have hd := List.nodup_flatten.mp F.nodup
  have hi : Function.Injective g := by
    intro i j h
    have hp := List.pairwise_iff_getElem.mp hd.2
    have he := congrArg Subtype.val h
    change {d | d ∈ e.holes[i]} = {d | d ∈ e.holes[j]} at he
    obtain ⟨d, hdi⟩ := List.exists_mem_of_ne_nil e.holes[i]
      (F.valid.nonempty _ (List.getElem_mem i.isLt))
    have hdj := (Set.ext_iff.mp he d).mp hdi
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (List.disjoint_left.mp (hp _ _ i.isLt j.isLt hlt) hdi hdj).elim
    · exact heq
    · exact (List.disjoint_left.mp (hp _ _ j.isLt i.isLt hgt) hdj hdi).elim
  have hs : Function.Surjective g := by
    intro s
    have hmem : s.val ∈ {c | ∃ d ∈ e.holes, c = {a | a ∈ d}} := by
      rw [← hcy]
      exact s.property
    obtain ⟨c, hc, he⟩ := hmem
    obtain ⟨i, hi, hh⟩ := List.getElem_of_mem hc
    exact ⟨⟨i, hi⟩, Subtype.ext (by change {d | d ∈ e.holes[i]} = s.val; rw [hh, he])⟩
  have hg (i : Fin e.holes.length) : (g i).val.ncard = e.holes[i].length := by
    change {d | d ∈ e.holes[i]}.ncard = e.holes[i].length
    rw [show {d | d ∈ e.holes[i]} = (e.holes[i].toFinset : Set m.Dart) by ext; simp,
      Set.ncard_coe_finset]
    exact List.toFinset_card_of_nodup (hd.1 _ (List.getElem_mem i.isLt))
  exact ⟨Equiv.ofBijective g ⟨hi, hs⟩, fun i => ⟨rfl, hg i⟩⟩

/-- Enumerating the cycles of the ball at the first settled history
preserves the ranked half-perimeters. -/
theorem rank_dualBall_eq_firstSettled {m : BMap} (hm : HasFiniteApproximants m)
    {r n : ℕ} (hn : FirstSettled m r n) (p : ℝ) (ℓ : ℕ) :
    rankFamily p (fun cy : dualBallCycles m.toRootedMap r => (cy.val.ncard : ℝ) / 2 / ℓ) =
      rankFamily p (fun i : Fin (layerAlgorithm.explore m n).holes.length =>
        ((layerAlgorithm.explore m n).holes[i].length : ℝ) / 2 / ℓ) := by
  obtain ⟨G, hG⟩ := firstSettled_cycles_equiv hm hn
  rw [← rankFamily_reindex G]
  congr 1
  funext i
  exact congrArg (fun k : ℕ => (k : ℝ) / 2 / ℓ) ((hG i).2)

/-- A measurable version of the ranked dual-ball readout on the common
support of the ordinary and infinite laws. -/
theorem aemeasurable_rank_dualBall {μ : Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) (r : ℕ) (p : ℝ) :
    AEMeasurable (fun m => rankFamily p (fun cy : dualBallCycles m.toRootedMap r =>
      (cy.val.ncard : ℝ) / 2 / ℓ)) μ := by
  let J := SettledHistory ℓ r
  let E (a : J) := a.event
  let m₀ (a : J) : BMap := Quotient.out (Classical.choose a.val.2.property).val
  have hm₀ (a : J) : Finite (m₀ a).Dart := allMapClasses_out_finite _
  have hrep (a : J) : InfBoltzmann.historyEvent layerAlgorithm a.val.1
      (Classical.choose a.val.2.property) = E a := Classical.choose_spec a.val.2.property
  let X (a : J) : EllDec p :=
    rankFamily p (fun i : Fin (layerAlgorithm.explore (m₀ a) a.val.1).holes.length =>
      ((layerAlgorithm.explore (m₀ a) a.val.1).holes[i].length : ℝ) / 2 / ℓ)
  let t (j : Option J) := j.elim (⋃ a, E a)ᶜ E
  let z (j : Option J) : EllDec p := j.elim 0 X
  have hmt (j : Option J) : MeasurableSet (t j) := by
    cases j with
    | none => exact (MeasurableSet.iUnion fun a => a.measurableSet_event).compl
    | some a => exact a.measurableSet_event
  have hpw : Pairwise fun i j => EqOn (fun _ : BMap => z i) (fun _ => z j) (t i ∩ t j) := by
    intro i j hij m hm
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact (hm.1 (mem_iUnion.mpr ⟨_, hm.2⟩)).elim
    · exact (hm.2 (mem_iUnion.mpr ⟨_, hm.1⟩)).elim
    · exact (Set.disjoint_left.mp (settledHistory_pairwise_disjoint ℓ r
        (fun h => hij (congrArg some h))) hm.1 hm.2).elim
  obtain ⟨F, hF, he⟩ := exists_measurable_piecewise t hmt (fun j (_ : BMap) => z j)
    (fun _ => measurable_const) hpw
  refine ⟨F, hF, ?_⟩
  filter_upwards [hs] with m ⟨hm, hp⟩
  obtain ⟨a, ha⟩ := exists_mem_settledHistory hm hp r
  have hh : (layerAlgorithm.explore (m₀ a) a.val.1).Same (layerAlgorithm.explore m a.val.1) :=
    show m ∈ InfBoltzmann.historyEvent layerAlgorithm a.val.1 (Classical.choose a.val.2.property) from
      (hrep a).symm ▸ ha
  exact (rank_dualBall_eq_firstSettled hm (a.property m ha) p ℓ).trans
    ((frontier_rank_same ℓ hh).symm.trans (he (some a) ha).symm)

/-- The rescaled ranked map path in the frozen statement of Theorem 6.8. -/
@[expose] noncomputable def rankedBallPath (θ : ℝ) (ℓ : ℕ) (m : BMap) (t : ℝ≥0) :
    EllDec (θ + 3 / 2) :=
  rankFamily (θ + 3 / 2) (fun cy : dualBallCycles m.toRootedMap ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ =>
    (cy.val.ncard : ℝ) / 2 / ℓ)

theorem isCadlag_rankedBallPath (θ : ℝ) (ℓ : ℕ) (m : BMap) :
    IsCadlag (rankedBallPath θ ℓ m) :=
  K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)
    (fun r => rankFamily _ (fun cy : dualBallCycles m.toRootedMap r => (cy.val.ncard : ℝ) / 2 / ℓ))

theorem aePath_rankedBall_of_approximants {μ : Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ) (θ : ℝ) :
    AEPath μ (rankedBallPath θ ℓ) :=
  ⟨fun t => aemeasurable_rank_dualBall hs ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊ _,
    Eventually.of_forall (isCadlag_rankedBallPath θ ℓ)⟩

theorem aePath_rankedBall_ordinary (q : ℕ → NNReal) (θ : ℝ) (ℓ : ℕ) :
    AEPath (boltzmannLaw q ℓ) (rankedBallPath θ ℓ) :=
  aePath_rankedBall_of_approximants ((P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ).mono
    fun m hm => let _ := hm.1; ⟨finite_hasFiniteApproximants m, hm.2⟩) θ

theorem aePath_rankedBall_infinite {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {μ : Measure BMap} {ℓ : ℕ} (hℓ : 0 < ℓ) (hμ : IsInfiniteBoltzmann q ℓ μ) :
    AEPath μ (rankedBallPath θ ℓ) :=
  aePath_rankedBall_of_approximants
    ((ae_hasFiniteApproximants hμ).and (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hℓ hμ)) θ

theorem aePath_rankedBall_pointed (q : ℕ → NNReal) (θ : ℝ) (ℓ : ℕ) :
    AEPath (pointedBoltzmannLaw q ℓ) (fun w => rankedBallPath θ ℓ w.map) := by
  have h (t : ℝ≥0) : Measurable (fun w : PMap => rankedBallPath θ ℓ w.map t) :=
    fun _ _ => trivial
  exact ⟨fun t => (h t).aemeasurable,
    Eventually.of_forall fun w => isCadlag_rankedBallPath θ ℓ w.map⟩

end GrowthFragmentationMartingales.T68R
