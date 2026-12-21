/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SpineLabelCoverage

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N21

variable {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}

/-- Absolute birth time of the side population carrying a generation/rank label. -/
noncomputable def labelBirthTime (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (n r : ℕ) : ℝ≥0∞ :=
  match labelDaughter α x y ζ ℓ n r with
  | none => ⊤
  | some j => birthTime α x y ζ (j :: leafAncestor ℓ n)

/-- Observe the side family at absolute time, counting it from its birth. -/
noncomputable def labelPopulationAt (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (n r : ℕ) (t : ℝ≥0) : Measure ℝ :=
  if labelBirthTime α x y ζ ℓ n r ≤ t then
    sideFamily α x y ζ ℓ n r (t - (labelBirthTime α x y ζ ℓ n r).toNNReal)
  else 0

private noncomputable def directSideAt (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (n j : ℕ) (t : ℝ≥0) : Measure ℝ :=
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  if j = ℓ n then
    if b ≤ (t : ℝ≥0∞) then
      liveAtom (cellAt α x y ζ u t) +
        Measure.sum fun k : {k : ℕ // b < birthTime α x y ζ (k :: u)} =>
          subtreePop α x y ζ (k.1 :: u) t
    else 0
  else subtreePop α x y ζ (j :: u) t

private theorem labelPopulationAt_of_some {ℓ : ℕ → ℕ} {n r j : ℕ} (t : ℝ≥0)
    (hj : labelDaughter α x y ζ ℓ n r = some j) :
    labelPopulationAt α x y ζ ℓ n r t = directSideAt α x y ζ ℓ n j t := by
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ (j :: u)
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · have hbfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hh : b.toNNReal ≤ t := ENNReal.toNNReal_mono ENNReal.coe_ne_top hb
    have he : b.toNNReal + (t - b.toNNReal) = t := add_tsub_cancel_of_le hh
    by_cases h : j = ℓ n
    · subst j
      have hb' : (birthTime α x y ζ (leafAncestor ℓ (n + 1))) = b := by rw [leafAncestor_succ]
      have hbc : birthTime α x y ζ (ℓ n :: leafAncestor ℓ n) ≤ t := hb
      simp only [labelPopulationAt, labelBirthTime, hj, hbc, ite_true, sideFamily, directSideAt, hb', hb]
      have hc : birthTime α x y ζ (ℓ n :: leafAncestor ℓ n) = b := rfl
      simp only [hc, he, liveAtom]
      have hcoe : (↑(birthTime α x y ζ (leafAncestor ℓ (n + 1))).toNNReal : ℝ≥0∞) =
          birthTime α x y ζ (leafAncestor ℓ (n + 1)) :=
        ENNReal.coe_toNNReal (hb' ▸ hbfin)
      rw [hcoe]
    · simp [labelPopulationAt, labelBirthTime, hj, hb, directSideAt, sideFamily, h, he, b, u]
  · have hbc : ¬ birthTime α x y ζ (j :: leafAncestor ℓ n) ≤ t := hb
    by_cases h : j = ℓ n
    · subst j
      simp only [labelPopulationAt, labelBirthTime, hj, hbc, ite_false, directSideAt, ite_true,
        leafAncestor_succ]
    · have hzero := subtreePop_eq_zero_before_birth (α := α) (x := x) (y := y) (ζ := ζ)
        (u := j :: u) (t := t) (not_le.mp hb)
      simpa only [labelPopulationAt, labelBirthTime, hj, hbc, ite_false, directSideAt, h] using hzero.symm

private theorem sum_directSideAt (ℓ : ℕ → ℕ) (n : ℕ) (t : ℝ≥0)
    (hb : birthTime α x y ζ (leafAncestor ℓ (n + 1)) ≠ ⊤) :
    (Measure.sum fun j : labelSet α x y ζ ℓ n => directSideAt α x y ζ ℓ n j.1 t) =
      sidePopulationAt α x y ζ ℓ n t := by
  classical
  let u := leafAncestor ℓ n
  let b := birthTime α x y ζ (leafAncestor ℓ (n + 1))
  let C := labelSet α x y ζ ℓ n
  let A : Set ℕ := {j | j ≠ ℓ n ∧ birthTime α x y ζ (j :: u) ≤ b}
  let D := directSideAt α x y ζ ℓ n
  have hcut : birthTime α x y ζ (ℓ n :: u) = b := by rw [← leafAncestor_succ]
  have hC (j : ℕ) : j ∈ C ↔ birthTime α x y ζ (j :: u) ≤ b := by
    have hu : birthTime α x y ζ u ≠ ⊤ := by
      have hh := hb
      rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at hh
      exact hh.1
    change negJumpTime (cell α x y ζ u) j ≤ negJumpTime (cell α x y ζ u) (ℓ n) ↔ _
    rw [← hcut, birthTime, birthTime, ENNReal.add_le_add_iff_left hu]
  ext S hS
  have hsum : (∑' j : C, D j.1 t S) = D (ℓ n) t S + ∑' j : A, subtreePop α x y ζ (j.1 :: u) t S := by
    rw [tsum_subtype C (fun j => D j t S), tsum_subtype A (fun j => subtreePop α x y ζ (j :: u) t S)]
    have hi : (∑' j : ℕ, if j = ℓ n then D j t S else 0) = D (ℓ n) t S :=
      tsum_ite_eq (ℓ n) (fun j => D j t S)
    rw [← hi, ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    by_cases h : j = ℓ n
    · subst j
      have hC' : ℓ n ∈ C := (hC _).mpr hcut.le
      simp [hC', A]
    · by_cases hj : birthTime α x y ζ (j :: u) ≤ b
      · have hC' : j ∈ C := (hC _).mpr hj
        simp [hC', A, h, hj, D, directSideAt, u]
      · have hC' : j ∉ C := mt (hC _).mp hj
        simp [hC', A, h, hj]
  rw [Measure.sum_apply _ hS]
  change (∑' j : C, D j.1 t S) = _
  rw [hsum]
  let M := liveAtom (cellAt α x y ζ u t) +
    Measure.sum (fun k : {k : ℕ // b < birthTime α x y ζ (k :: u)} =>
      subtreePop α x y ζ (k.1 :: u) t)
  let N := Measure.sum (fun j : A => subtreePop α x y ζ (j.1 :: u) t)
  have he : D (ℓ n) t = if b ≤ (t : ℝ≥0∞) then M else 0 := by
    change directSideAt α x y ζ ℓ n (ℓ n) t = _
    simp only [directSideAt, ite_true]
    rfl
  change D (ℓ n) t S + _ = (if b ≤ (t : ℝ≥0∞) then M + N else N) S
  rw [he, ← Measure.sum_apply _ hS]
  split <;> simp [N]

/-- The measure obtained by summing Theorem 4.2's labelled side families agrees
with the genealogical side population, including the switch. -/
theorem sum_labelPopulationAt (ℓ : ℕ → ℕ) (n : ℕ) (t : ℝ≥0)
    (hy : ∀ u, IsCadlag (y u))
    (hb : birthTime α x y ζ (leafAncestor ℓ (n + 1)) ≠ ⊤) :
    Measure.sum (fun r => labelPopulationAt α x y ζ ℓ n r t) =
      sidePopulationAt α x y ζ ℓ n t := by
  classical
  let A := labelSet α x y ζ ℓ n
  have hfin : negJumpTime (cell α x y ζ (leafAncestor ℓ n)) (ℓ n) ≠ ⊤ := by
    rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at hb
    exact hb.2
  let e (j : A) := (existsUnique_labelDaughter_of_mem hy hfin j.2).exists.choose
  have he (j : A) : labelDaughter α x y ζ ℓ n (e j) = some j.1 :=
    (existsUnique_labelDaughter_of_mem hy hfin j.2).exists.choose_spec
  have hein : Function.Injective e := by
    intro j k h
    apply Subtype.ext
    have hj := he j
    rw [h, he k] at hj
    exact (Option.some.inj hj).symm
  have hnone (r : ℕ) (hr : r ∉ range e) : labelDaughter α x y ζ ℓ n r = none := by
    cases h : labelDaughter α x y ζ ℓ n r with
    | none => rfl
    | some j =>
      have hj := (labelDaughter_some_spec h).1
      exact (hr ⟨⟨j, hj⟩, (existsUnique_labelDaughter_of_mem hy hfin hj).unique (he ⟨j, hj⟩) h⟩).elim
  rw [← sum_directSideAt ℓ n t hb]
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
  let F (r : ℕ) := labelPopulationAt α x y ζ ℓ n r t S
  have hsupp : Function.support F ⊆ range e := by
    intro r hr
    by_contra hn
    exact hr (by simp [F, labelPopulationAt, labelBirthTime, hnone r hn])
  rw [← hein.tsum_eq hsupp]
  exact tsum_congr fun j => congrArg (fun m : Measure ℝ => m S) (labelPopulationAt_of_some t (he j))

/-- Point-measure readback in the generation/rank labels of Theorem 4.2. -/
theorem pop_eq_tagged_add_labelPopulation (ℓ : ℕ → ℕ) (t : ℝ≥0)
    (hy : ∀ u, IsCadlag (y u))
    (hfin : ∀ n, birthTime α x y ζ (leafAncestor ℓ n) ≠ ⊤)
    (ht : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ) :
    pop α x y ζ t = liveAtom (taggedPath α x y ζ ℓ t).1 +
      Measure.sum (fun n : ℕ => Measure.sum (fun r => labelPopulationAt α x y ζ ℓ n r t)) := by
  classical
  obtain ⟨n, hb, hn⟩ := exists_birthInterval_of_lt_leafBirthTime ht
  rw [pop_eq_tagged_add_side ℓ n t hb hn]
  ext S hS
  have hh (i : ℕ) := sum_labelPopulationAt ℓ i t hy (hfin (i + 1))
  simp_rw [hh]
  simp only [Measure.add_apply, Measure.finsetSum_apply _ _ S, Measure.sum_apply _ hS]
  congr 1
  symm
  apply tsum_eq_sum (s := Finset.range (n + 1))
  intro i hi
  have hni : n + 1 ≤ i := le_of_not_gt (fun he => hi (Finset.mem_range.mpr he))
  have hbefore : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ i) :=
    hn.trans_le (monotone_leafAncestor_birthTime hni)
  have he (r : ℕ) : labelPopulationAt α x y ζ ℓ i r t = 0 := by
    unfold labelPopulationAt labelBirthTime
    cases h : labelDaughter α x y ζ ℓ i r with
    | none => simp
    | some j =>
      have hh := hbefore.trans_le (show birthTime α x y ζ (leafAncestor ℓ i) ≤
          birthTime α x y ζ (j :: leafAncestor ℓ i) by rw [birthTime]; exact le_add_right le_rfl)
      simp [hh.not_ge]
  rw [← sum_labelPopulationAt ℓ i t hy (hfin _), Measure.sum_eq_zero.mpr he]
  simp

end GrowthFragmentationMartingales.N28
