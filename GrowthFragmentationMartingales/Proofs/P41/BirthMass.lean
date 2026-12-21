/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.CutRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N6

/-- Split a generation into the subtrees of the Eve cell's daughters. -/
theorem tsum_generation_succ (n : ℕ) (F : Ulam → ℝ≥0∞) :
    (∑' v : {v : Ulam // v.length = n + 1}, F v) =
      ∑' j : ℕ, ∑' u : {u : Ulam // u.length = n}, F (u.val ++ [j]) := by
  let e (p : ℕ × {u : Ulam // u.length = n}) : {v : Ulam // v.length = n + 1} :=
    ⟨p.2.val ++ [p.1], by simp [p.2.property]⟩
  have he : Function.Bijective e := by
    constructor
    · intro p r h
      have hh := congrArg (fun v : {v : Ulam // v.length = n + 1} => v.val.reverse) h
      simp only [e, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hh
      exact Prod.ext hh.1 (Subtype.ext (List.reverse_injective hh.2))
    · rintro ⟨u, hu⟩
      induction u using List.reverseRecOn with
      | nil => simp at hu
      | append_singleton u j _ =>
        exact ⟨(j, ⟨u, Nat.add_right_cancel (by simpa only [List.length_append, List.length_singleton] using hu)⟩), rfl⟩
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.ofBijective e he).tsum_eq (fun v => F v)).symm

/-- The expected mass computation uses the sizes at birth, before the daughter drivers act. -/
noncomputable def generationBirthMass (α x q : ℝ) (D : DrivingArray) (n : ℕ) : ℝ≥0∞ :=
  ∑' v : {v : Ulam // v.length = n}, birthWeight q
    (initialSize α x (fun u => (D u).1.1) (fun u => (D u).2) v)

theorem measurable_initialSize_array {A : Type*} [MeasurableSpace A] {x : A → ℝ}
    {D : A → DrivingArray} (hx : Measurable x) (hD : Measurable D) (α : ℝ) (u : Ulam) :
    Measurable (fun a => initialSize α (x a) (fun v => (D a v).1.1) (fun v => (D a v).2) u) := by
  induction u with
  | nil => exact hx
  | cons j u ih =>
    have he (a : A) : cell α (x a) (fun v => (D a v).1.1) (fun v => (D a v).2) u =
        cellProcess α (initialSize α (x a) (fun v => (D a v).1.1) (fun v => (D a v).2) u)
          (D a u).1.1 (D a u).2 := by cases u <;> rfl
    simp only [initialSize, he]
    exact (measurable_ranked_cellProcess ih (hD.eval (a := u)).fst (hD.eval (a := u)).snd α j).2

theorem measurable_generationBirthMass {A : Type*} [MeasurableSpace A] {x : A → ℝ}
    {D : A → DrivingArray} (hx : Measurable x) (hD : Measurable D) (α q : ℝ) (n : ℕ) :
    Measurable (fun a => generationBirthMass α (x a) q (D a) n) :=
  Measurable.tsum fun v => (measurable_birthWeight q).comp (measurable_initialSize_array hx hD α v)

/-- Starting sizes within a subtree use only the drivers from that subtree. -/
theorem initialSize_subtree (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (v u : Ulam) :
    initialSize α x y l (u ++ v) =
      initialSize α (initialSize α x y l v) (fun i => y (i ++ v)) (fun i => l (i ++ v)) u := by
  cases u with
  | nil => rfl
  | cons j u => simp only [List.cons_append, initialSize, cell_subtree]

@[simp] theorem generationBirthMass_zero (α x q : ℝ) (D : DrivingArray) :
    generationBirthMass α x q D 0 = birthWeight q x := by
  rw [generationBirthMass, tsum_eq_single (⟨[], rfl⟩ : {v : Ulam // v.length = 0})]
  · rfl
  · intro v hv
    exact (hv (Subtype.ext (List.length_eq_zero_iff.mp v.2))).elim

theorem generationBirthMass_succ (α x q : ℝ) (D : DrivingArray) (n : ℕ) :
    generationBirthMass α x q D (n + 1) = ∑' j,
      generationBirthMass α (negJumpSize (motherPath α x (D [])) j) q (fun u => D (u ++ [j])) n := by
  unfold generationBirthMass
  rw [tsum_generation_succ n (fun v => birthWeight q (initialSize α x (fun u => (D u).1.1) (fun u => (D u).2) v))]
  apply tsum_congr fun j => tsum_congr fun v => ?_
  rw [initialSize_subtree]
  rfl

theorem negJumpSize_eq_zero_of_unranked {f : Path} {j : ℕ}
    (h : ¬ ∃ s, IsRankedNegJump f j s) : negJumpSize f j = 0 := by
  classical
  simp [negJumpSize, h]

theorem negJumpSize_eq_zero_or_pos (f : Path) (j : ℕ) :
    negJumpSize f j = 0 ∨ 0 < negJumpSize f j := by
  by_cases h : ∃ s, IsRankedNegJump f j s
  · obtain ⟨s, hs⟩ := h
    exact Or.inr ((negJumpSize_of_rank hs).symm ▸ hs.1)
  · exact Or.inl (negJumpSize_eq_zero_of_unranked h)

theorem negJumpSize_motherPath_dead_start {α x : ℝ} (hx : ¬ 0 < x) (d : KilledDriver) (j : ℕ) :
    negJumpSize (motherPath α x d) j = 0 := by
  apply negJumpSize_eq_zero_of_unranked
  rintro ⟨s, hs⟩
  have h : motherPath α x d = 0 := funext fun t => by simp [motherPath, cellProcess, hx]
  simpa [h, negJump] using hs.1

/-- The daughter-root mass has mean equal to the parent's birth weight. -/
theorem lintegral_generationBirthMass {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (α x : ℝ) (n : ℕ) :
    (∫⁻ D, generationBirthMass α x q D n ∂μ.map (drivingArray h)) = birthWeight q x := by
  let := (h.isDriver []).isProbabilityMeasure
  let ν := μ.map (drivingArray h)
  let Q := μ.map (fun w => drivingArray h w [])
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  have hD := measurable_drivingArray h
  have hQ : Measurable (fun w => drivingArray h w []) := hD.eval (a := [])
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  induction n generalizing x with
  | zero => simp [ν]
  | succ n ih =>
    let L (j : ℕ) (p : KilledDriver × (ℕ → DrivingArray)) :=
      generationBirthMass α (negJumpSize (motherPath α x p.1) j) q (p.2 j) n
    have hb (j : ℕ) : Measurable (fun d : KilledDriver => negJumpSize (motherPath α x d) j) :=
      (measurable_ranked_cellProcess measurable_const measurable_fst measurable_snd α j).2
    have hm (j : ℕ) : Measurable (L j) := measurable_generationBirthMass
      ((hb j).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd) α q n
    have hW : Measurable (fun w => (drivingArray h w [], fun j u => drivingArray h w (u ++ [j]))) :=
      hQ.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hD.eval (a := u ++ [j]))
    calc
      _ = ∫⁻ w, generationBirthMass α x q (drivingArray h w) (n + 1) ∂μ :=
        lintegral_map (measurable_generationBirthMass measurable_const measurable_id α q (n + 1)) hD
      _ = ∫⁻ p, ∑' j, L j p ∂Q.prod N := by
        rw [← map_root_daughterArrays h, lintegral_map (Measurable.tsum hm) hW]
        exact lintegral_congr fun w => generationBirthMass_succ α x q (drivingArray h w) n
      _ = ∫⁻ d, ∑' j, birthWeight q (negJumpSize (motherPath α x d) j) ∂Q := by
        rw [lintegral_prod _ (Measurable.tsum hm).aemeasurable]
        apply lintegral_congr
        intro d
        have hL (j : ℕ) : Measurable (fun D : ℕ → DrivingArray => L j (d, D)) :=
          (hm j).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_tsum (fun j => (hL j).aemeasurable)]
        apply tsum_congr
        intro j
        let L' (U : DrivingArray) := generationBirthMass α (negJumpSize (motherPath α x d) j) q U n
        have hL' : Measurable L' := measurable_generationBirthMass measurable_const measurable_id α q n
        exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).lintegral_comp hL').trans (ih _)

      _ = _ := by
        have hsum : Measurable (fun d => ∑' j, birthWeight q (negJumpSize (motherPath α x d) j)) :=
          Measurable.tsum fun j => (measurable_birthWeight q).comp (hb j)
        rw [lintegral_map hsum hQ]
        by_cases hx : 0 < x
        · exact (lintegral_tsum_daughterBirthWeight (α := α) (h.isDriver []) hq hneg hx).trans
            (by simp [birthWeight, hx])
        · simp [negJumpSize_motherPath_dead_start hx, birthWeight, hx]

end GrowthFragmentationMartingales.N20
