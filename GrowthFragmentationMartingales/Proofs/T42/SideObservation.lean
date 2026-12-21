/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.PopulationObservation
public import GrowthFragmentationMartingales.Proofs.L32.PastPopulation

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

local instance sideObservationUlamMeasurable : MeasurableSpace Ulam := ⊤
local instance sideObservationUlamSingleton : MeasurableSingletonClass Ulam := ⟨fun _ => trivial⟩

/-- At each realized generation, the side population and its jump size are
measurable observations of the cell paths and the leaf. -/
theorem exists_sideFamily_observation (α : ℝ) (n r : ℕ) :
    ∃ A : TaggedCells → ((ℝ≥0 → Measure ℝ) × ℝ), Measurable A ∧
      ∀ x y ζ ℓ, (∀ u, IsCadlag (y u)) → birthTime α x y ζ (leafAncestor ℓ (n + 1)) ≠ ⊤ →
        A (cell α x y ζ, ℓ) = (sideFamily α x y ζ ℓ n r, labelJumpSize α x y ζ ℓ n r) := by
  classical
  choose B Z hB hZ hrep using exists_ranked_cell_observation α
  obtain ⟨E, hE, hEe⟩ := exists_measurable_cellEval_observation
  let R := TaggedCells
  let X (p : R) := p.1
  let tag (p : R) := p.2
  let u (p : R) := leafAncestor (tag p) n
  let j (p : R) := tag p n
  let f (p : R) := X p (u p)
  let b (p : R) (k : ℕ) := B k (f p)
  let s (p : R) := b p (j p)
  let z (p : R) (k : ℕ) := if k = j p then E (f p, (b p k).toNNReal) else Z k (f p)
  have hX : Measurable X := measurable_fst
  have hl : Measurable tag := measurable_snd
  have hu : Measurable u := (N20.measurable_leafAncestor n).comp hl
  have hj : Measurable j := (measurable_pi_apply n).comp hl
  have hf : Measurable f := N20.measurable_row_eval.comp (hu.prodMk hX)
  have hb (k : ℕ) : Measurable (fun p => b p k) := (hB k).comp hf
  have hs : Measurable s :=
    (measurable_from_prod_countable_left (f := fun p : R × ℕ => b p.1 p.2) hb).comp
      (measurable_id.prodMk hj)
  have hz (k : ℕ) : Measurable (fun p => z p k) :=
    (hE.comp (hf.prodMk (hb k).ennreal_toNNReal)).ite
      (measurableSet_eq_fun measurable_const hj) ((hZ k).comp hf)
  have hcellRep {x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
      (hy : ∀ u, IsCadlag (y u)) (v : Ulam) :
      (∀ k, B k (cell α x y ζ v) = negJumpTime (cell α x y ζ v) k ∧
        Z k (cell α x y ζ v) = negJumpSize (cell α x y ζ v) k) ∧
      ∀ t, E (cell α x y ζ v, t) = cell α x y ζ v t := by
    have hc : cell α x y ζ v = cellProcess α (N6.initialSize α x y ζ v) (y v) (ζ v) := by
      cases v <;> rfl
    rw [hc]
    exact ⟨fun k => hrep k _ _ _ (hy v), hEe _ _ _ _ (hy v)⟩
  let ix (p : R) := observedSideIndex (b p) (z p) (s p) r
  have hix : Measurable ix := measurable_observedSideIndex hb hz hs r
  let ab (p : R) (v : Ulam) := (observedBirthTime B (X p) v).toNNReal
  let S (p : R) := ab p (j p :: u p)
  have hab (v : Ulam) : Measurable (fun p => ab p v) :=
    ((measurable_observedBirthTime B hB v).comp hX).ennreal_toNNReal
  have haddr : Measurable (fun p => j p :: u p) := (measurable_of_countable (fun p : ℕ × Ulam => p.1 :: p.2)).comp
    (hj.prodMk hu)
  have hS : Measurable S :=
    (measurable_from_prod_countable_left (f := fun p : R × Ulam => ab p.1 p.2) hab).comp
      (measurable_id.prodMk haddr)
  let Pop (p : R × ℕ) (t : ℝ≥0) : Measure ℝ :=
    match p.2 with
    | 0 => 0
    | k + 1 =>
      if k = j p.1 then observedSwitchPop B E (X p.1) (u p.1) (S p.1) t
      else observedSubtreePop B E (X p.1) (k :: u p.1) (ab p.1 (k :: u p.1) + t)
  have hPop (t : ℝ≥0) : Measurable (fun p => Pop p t) := by
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k =>
      let v (p : R) := k :: u p
      have hv : Measurable v := (measurable_of_countable (List.cons k)).comp hu
      have ha : Measurable (fun p => ab p (v p)) :=
        (measurable_from_prod_countable_left (f := fun p : R × Ulam => ab p.1 p.2) hab).comp
          (measurable_id.prodMk hv)
      exact ((measurable_observedSwitchPop hB hE).comp
        ((hX.prodMk (hS.prodMk measurable_const)).prodMk hu)).ite
        (measurableSet_eq_fun measurable_const hj)
        ((measurable_observedSubtreePop hB hE).comp ((hX.prodMk (ha.add_const t)).prodMk hv))
  let Size (p : R × ℕ) : ℝ := match p.2 with
    | 0 => 0
    | k + 1 => z p.1 k
  have hSize : Measurable Size := by
    apply measurable_from_prod_countable_left
    intro k
    cases k with
    | zero => exact measurable_const
    | succ k => exact hz k
  let W (p : R) := (Pop (p, ix p), Size (p, ix p))
  have hW : Measurable W :=
    ((Measurable.of_eval hPop).prodMk hSize).comp (measurable_id.prodMk hix)
  refine ⟨W, hW, ?_⟩
  intro x y ζ ℓ hy hfin
  let p : R := (cell α x y ζ, ℓ)
  change W p = _
  have hbirth (k : ℕ) : b p k = negJumpTime (cell α x y ζ (leafAncestor ℓ n)) k :=
    ((hcellRep hy (leafAncestor ℓ n)).1 k).1
  have hinj : InjOn (b p) {k | b p k ≤ s p} := by
    have ht : s p ≠ ⊤ := by
      change b p (ℓ n) ≠ ⊤
      rw [hbirth]
      rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at hfin
      exact hfin.2
    intro k hk l _ hkl
    have hk' : b p k ≤ s p := hk
    exact N6.rank_eq_of_time_eq ((hbirth k).symm.trans_ne (ne_top_of_le_ne_top ht hk'))
      ((hbirth k).symm.trans (hkl.trans (hbirth l)))
  have hixeq : ix p = sideIndex (b p) (z p) (s p) r := observedSideIndex_eq r hinj
  have ha (v : Ulam) : ab p v = (birthTime α x y ζ v).toNNReal :=
    congrArg ENNReal.toNNReal (observedBirthTime_eq_birthTime B
      (fun u j => ((hcellRep hy u).1 j).1) v)
  have hs' : S p = (birthTime α x y ζ (leafAncestor ℓ (n + 1))).toNNReal := by
    change ab p (ℓ n :: leafAncestor ℓ n) = _
    rw [ha, leafAncestor_succ]
  have hsize (k : ℕ) : z p k = taggedJumpSize α x y ζ ℓ n k := by
    change (if k = ℓ n then E (cell α x y ζ (leafAncestor ℓ n), (b p k).toNNReal) else
      Z k (cell α x y ζ (leafAncestor ℓ n))) = _
    rw [hbirth, taggedJumpSize, (hcellRep hy (leafAncestor ℓ n)).2,
      ((hcellRep hy (leafAncestor ℓ n)).1 k).2]
  have hrank (k : ℕ) : (sidePredecessors (b p) (z p) (s p) k).encard = labelRank α x y ζ ℓ n k := by
    change (sidePredecessors (b p) (z p) (b p (ℓ n)) k).encard = labelRank α x y ζ ℓ n k
    unfold sidePredecessors labelRank labelSet
    simp_rw [hbirth, hsize, Set.mem_ofPred_eq]
  have hvalid (k : ℕ) : b p k ≤ s p ↔ k ∈ labelSet α x y ζ ℓ n := by
    change b p k ≤ b p (ℓ n) ↔ _
    rw [hbirth, hbirth]
    rfl
  cases hD : labelDaughter α x y ζ ℓ n r with
  | none =>
    have hn : ¬∃ k, b p k ≤ s p ∧ (sidePredecessors (b p) (z p) (s p) k).encard = r := by
      rintro ⟨k, hk, hr⟩
      have hex : ∃ k ∈ labelSet α x y ζ ℓ n, labelRank α x y ζ ℓ n k = r :=
        ⟨k, (hvalid k).mp hk, (hrank k).symm.trans hr⟩
      rw [labelDaughter, dite_eq_left hex] at hD
      contradiction
    have hi : ix p = 0 := hixeq.trans (dite_eq_right hn)
    simp only [W, hi, Pop, Size, labelJumpSize, hD]
    congr 1
    funext t
    rw [sideFamily, hD]
  | some k =>
    have hex : k ∈ labelSet α x y ζ ℓ n ∧ labelRank α x y ζ ℓ n k = r := by
      unfold labelDaughter at hD
      split_ifs at hD with h
      exact (Option.some.inj hD) ▸ h.choose_spec
    have hi : ix p = k + 1 :=
      hixeq.trans ((sideIndex_eq_succ_iff hinj).mpr ⟨(hvalid k).mpr hex.1, (hrank k).trans hex.2⟩)
    simp only [W, hi, Size, labelJumpSize, hD, hsize]
    congr 1
    funext t
    change (if k = ℓ n then observedSwitchPop B E (cell α x y ζ) (leafAncestor ℓ n) (S p) t
      else observedSubtreePop B E (cell α x y ζ) (k :: leafAncestor ℓ n)
        (ab p (k :: leafAncestor ℓ n) + t)) = _
    rw [sideFamily, hD]
    by_cases hk : k = ℓ n
    · simp only [hk, ite_true, hs']
      exact observedSwitchPop_eq B E (fun v j => ((hcellRep hy v).1 j).1)
        (fun v t => (hcellRep hy v).2 t) _ _ _
    · simp only [hk, ite_false, ha]
      exact observedSubtreePop_eq_subtreePop B E (fun v j => ((hcellRep hy v).1 j).1)
        (fun v t => (hcellRep hy v).2 t) _ _

end GrowthFragmentationMartingales.N21
