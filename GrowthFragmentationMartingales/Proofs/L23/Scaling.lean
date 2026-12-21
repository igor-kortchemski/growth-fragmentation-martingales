/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.Generations

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N19

open N5 N6

private def LiveNegativeJump (y : Path) (l : ℝ≥0∞) :=
  {s : ℝ≥0 | 0 < s ∧ (s : ℝ≥0∞) < l ∧ signedJump y s < 0}

private noncomputable def liveEventEquiv {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) :
    LiveNegativeJump y l ≃ {t : ℝ≥0 | 0 < negJump (cellProcess α x y l) t} := by
  let f (s : LiveNegativeJump y l) : {t : ℝ≥0 | 0 < negJump (cellProcess α x y l) t} :=
    ⟨eventTime α x y s.1, (negJump_eventTime_pos_iff hy hx s.2.1 s.2.2.1).mpr s.2.2.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    exact Subtype.ext ((eventTime_strictMono hy hx).injective (congrArg Subtype.val h))
  · intro t
    have ht : 0 < t.1 := by
      by_contra! h
      have hh : 0 < negJump (cellProcess α x y l) t.1 := t.2
      rw [le_antisymm h bot_le, negJump_zero] at hh
      exact (lt_irrefl 0) hh
    obtain ⟨s, hs0, hsl, hsn, he⟩ := exists_eventTime_of_negJump_pos hy hx ht t.2
    exact ⟨⟨s, hs0, hsl, hsn⟩, Subtype.ext he⟩

private noncomputable def driverDrop (y : Path) (s : ℝ≥0) : ℝ :=
  Real.exp (Function.leftLim y s) * (1 - Real.exp (signedJump y s))

private theorem liveEventEquiv_drop {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (s : LiveNegativeJump y l) :
    negJump (cellProcess α x y l) ((liveEventEquiv hy hx (α := α)) s).1 =
      x * driverDrop y s.1 := by
  change negJump (cellProcess α x y l) (eventTime α x y s.1) = _
  rw [negJump_eventTime hy hx s.2.1 s.2.2.1, ite_eq_left s.2.2.2, driverDrop, mul_assoc]

private def predecessors (f : Path) (s : ℝ≥0) : Set ℝ≥0 :=
  {t | negJump f s < negJump f t ∨ (negJump f t = negJump f s ∧ s < t)}

private theorem rank_iff_driver_rank {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (s : LiveNegativeJump y l) (j : ℕ) :
    IsRankedNegJump (cellProcess α x y l) j (eventTime α x y s.1) ↔
      {t : LiveNegativeJump y l | driverDrop y s.1 < driverDrop y t.1 ∨
        (driverDrop y t.1 = driverDrop y s.1 ∧ s.1 < t.1)}.encard = j := by
  let X := cellProcess α x y l
  let e := liveEventEquiv (α := α) hy hx (l := l)
  let A := {t : LiveNegativeJump y l | driverDrop y s.1 < driverDrop y t.1 ∨
    (driverDrop y t.1 = driverDrop y s.1 ∧ s.1 < t.1)}
  let B := predecessors X (e s).1
  have hpos (t : B) : 0 < negJump X t.1 :=
    t.2.elim (fun h => (e s).2.trans h) (fun h => h.1.symm ▸ (e s).2)
  have he (t : LiveNegativeJump y l) : (e t).1 ∈ B ↔ t ∈ A := by
    change (negJump X (e s).1 < negJump X (e t).1 ∨
      negJump X (e t).1 = negJump X (e s).1 ∧ (e s).1 < (e t).1) ↔ _
    rw [liveEventEquiv_drop hy hx, liveEventEquiv_drop hy hx]
    change (x * driverDrop y s.1 < x * driverDrop y t.1 ∨
      x * driverDrop y t.1 = x * driverDrop y s.1 ∧
        eventTime α x y s.1 < eventTime α x y t.1) ↔ _
    simp only [A, mem_ofPred_eq, mul_lt_mul_iff_right₀ hx, mul_right_inj' hx.ne',
      (eventTime_strictMono hy hx).lt_iff_lt]
  let g (t : A) : B := ⟨(e t.1).1, (he t.1).mpr t.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply e.injective
      exact Subtype.ext (congrArg (fun t : B => t.1) hab)
    · intro t
      let z := e.symm ⟨t.1, hpos t⟩
      have hz : (e z).1 = t.1 := congrArg Subtype.val (e.apply_symm_apply _)
      refine ⟨⟨z, (he z).mp (hz.symm ▸ t.2)⟩, Subtype.ext hz⟩
  change (0 < negJump X (e s).1 ∧ B.encard = j) ↔ A.encard = j
  rw [← Set.encard_congr (Equiv.ofBijective g hg)]
  exact and_iff_right (e s).2

/-- At fixed driver data, scaling the starting size scales each ranked daughter size.
The physical order of any two live jump times is preserved, including when sizes tie. -/
theorem negJumpSize_cellProcess_eq_unit_mul {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 ≤ x) (j : ℕ) :
    negJumpSize (cellProcess α x y l) j = x * negJumpSize (cellProcess α 1 y l) j := by
  classical
  rcases hx.eq_or_lt with hzero | hx
  · subst x
    have h (s : ℝ≥0) : negJump (cellProcess α 0 y l) s = 0 := by simp [cellProcess, negJump]
    simp [negJumpSize, IsRankedNegJump, h]
  · have htransport (z z' : ℝ) (hz : 0 < z) (hz' : 0 < z') {t : ℝ≥0}
        (ht : IsRankedNegJump (cellProcess α z y l) j t) :
        ∃ s : LiveNegativeJump y l, eventTime α z y s.1 = t ∧
          IsRankedNegJump (cellProcess α z' y l) j (eventTime α z' y s.1) := by
      let e := liveEventEquiv (α := α) hy hz (l := l)
      let s := e.symm ⟨t, ht.1⟩
      have he : eventTime α z y s.1 = t := congrArg Subtype.val (e.apply_symm_apply _)
      exact ⟨s, he, (rank_iff_driver_rank hy hz' s j).mpr
        ((rank_iff_driver_rank hy hz s j).mp (he.symm ▸ ht))⟩
    by_cases hr : ∃ t, IsRankedNegJump (cellProcess α x y l) j t
    · obtain ⟨t, ht⟩ := hr
      obtain ⟨s, he, hs⟩ := htransport x 1 hx one_pos ht
      rw [negJumpSize_of_rank ht, negJumpSize_of_rank hs, ← he]
      have h₁ := liveEventEquiv_drop (α := α) hy hx s
      have h₂ := liveEventEquiv_drop (α := α) hy one_pos s
      change negJump (cellProcess α x y l) (eventTime α x y s.1) = _ at h₁
      change negJump (cellProcess α 1 y l) (eventTime α 1 y s.1) = _ at h₂
      rw [h₁, h₂, one_mul]
    · have h₁ : ¬∃ t, IsRankedNegJump (cellProcess α 1 y l) j t := by
        rintro ⟨t, ht⟩
        obtain ⟨s, _, hs⟩ := htransport 1 x one_pos hx ht
        exact hr ⟨eventTime α x y s.1, hs⟩
      simp [negJumpSize, hr, h₁]

theorem initialSize_nonneg {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hx : 0 ≤ x) (u : Ulam) : 0 ≤ initialSize α x y l u := by
  classical
  cases u with
  | nil => exact hx
  | cons j u =>
    change 0 ≤ negJumpSize (cell α x y l u) j
    unfold negJumpSize
    split_ifs
    · unfold negJump
      split_ifs with h
      · exact sub_nonneg.mpr h.2.le
      · exact le_rfl
    · exact le_rfl

/-- All birth sizes scale by the initial size. -/
theorem initialSize_eq_unit_mul {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hx : 0 ≤ x) (hy : ∀ u, IsCadlag (y u)) (u : Ulam) :
    initialSize α x y l u = x * initialSize α 1 y l u := by
  induction u with
  | nil => simp [initialSize]
  | cons j v ih =>
    have he (z : ℝ) : cell α z y l v = cellProcess α (initialSize α z y l v) (y v) (l v) := by
      cases v <;> rfl
    rw [initialSize, initialSize, he x, he 1,
      negJumpSize_cellProcess_eq_unit_mul (hy v) (initialSize_nonneg hx v),
      negJumpSize_cellProcess_eq_unit_mul (hy v) (initialSize_nonneg zero_le_one v), ih, mul_assoc]

private theorem initialSize_subtree (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (v u : Ulam) :
    initialSize α x y l (u ++ v) = initialSize α (initialSize α x y l v)
      (fun z => y (z ++ v)) (fun z => l (z ++ v)) u := by
  cases u with
  | nil => rfl
  | cons j u => simp only [List.cons_append, initialSize, cell_subtree α x y l v u]

private theorem sizeWeight_mul (q : ℝ) (hq : 0 < q) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    sizeWeight q (x * z) = ENNReal.ofReal (x ^ q) * sizeWeight q z := by
  rcases hx.eq_or_lt with h | h <;> rcases hz.eq_or_lt with h' | h'
  · simp [← h, ← h', sizeWeight, Real.zero_rpow hq.ne']
  · simp [← h, sizeWeight, Real.zero_rpow hq.ne']
  · simp [← h', sizeWeight]
  · simp only [sizeWeight, mul_pos h h', h', ite_true, Real.mul_rpow hx hz,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx q)]

private def reverseGeneration (n : ℕ) :
    {u : Ulam // u.length = n} ≃ {u : Ulam // u.length = n} where
  toFun u := ⟨u.1.reverse, by simpa using u.2⟩
  invFun u := ⟨u.1.reverse, by simpa using u.2⟩
  left_inv u := Subtype.ext (List.reverse_reverse _)
  right_inv u := Subtype.ext (List.reverse_reverse _)

private noncomputable def snocGeneration (n : ℕ) :
    (ℕ × {u : Ulam // u.length = n}) ≃ {u : Ulam // u.length = n + 1} :=
  ((Equiv.prodCongr (Equiv.refl _) (reverseGeneration n)).trans
    (PlanarMapsGrowthFragmentations.Generations.generationSuccEquiv n)).trans
      (reverseGeneration (n + 1))

theorem tsum_generation_snoc (n : ℕ) (f : Ulam → ℝ≥0∞) :
    (∑' u : {u : Ulam // u.length = n + 1}, f u.1) =
      ∑' j : ℕ, ∑' u : {u : Ulam // u.length = n}, f (u.1 ++ [j]) := by
  rw [← (snocGeneration n).tsum_eq (fun u => f u.1), ENNReal.tsum_prod']
  apply tsum_congr fun j => tsum_congr fun u => ?_
  change f ((j :: u.1.reverse).reverse) = _
  rw [List.reverse_cons, List.reverse_reverse]

variable {Ω : Type*} [MeasurableSpace Ω]
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

omit [MeasurableSpace Ω] in
/-- The next generation decomposes over the normalized daughter subtrees. -/
theorem genBirthSum_succ_eq_subtrees {α x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q)
    (w : Ω) (hy : ∀ u, IsCadlag (ξ w u)) (n : ℕ) :
    genBirthSum (ξ := ξ) (ζ := ζ) α x q (n + 1) w =
      ∑' j : ℕ, birthWeight (ξ := ξ) (ζ := ζ) α x q w [j] *
        genBirthSum (ξ := fun w u => ξ w (u ++ [j])) (ζ := fun w u => ζ w (u ++ [j]))
          α 1 q n w := by
  unfold genBirthSum
  rw [tsum_generation_snoc]
  apply tsum_congr
  intro j
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  let z := initialSize α x (ξ w) (ζ w) [j]
  have hz : 0 ≤ z := initialSize_nonneg hx _
  rw [birthWeight, initialSize_subtree, initialSize_eq_unit_mul hz (fun u => hy (u ++ [j])),
    sizeWeight_mul q hq hz (initialSize_nonneg zero_le_one _)]
  rw [birthWeight, birthWeight]
  have hscale : sizeWeight q z = ENNReal.ofReal (z ^ q) := by
    rcases hz.eq_or_lt with he | hp
    · simp [← he, sizeWeight, Real.zero_rpow hq.ne']
    · simp [hp, sizeWeight]
  rw [hscale]

omit [MeasurableSpace Ω] in
theorem genBirthSum_eq_size_mul {α x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q)
    (w : Ω) (hy : ∀ u, IsCadlag (ξ w u)) (n : ℕ) :
    genBirthSum (ξ := ξ) (ζ := ζ) α x q n w =
      ENNReal.ofReal (x ^ q) * genBirthSum (ξ := ξ) (ζ := ζ) α 1 q n w := by
  unfold genBirthSum birthWeight
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun u => by
    rw [initialSize_eq_unit_mul hx hy, sizeWeight_mul q hq hx (initialSize_nonneg zero_le_one _)]

/-- Scaling of the frozen limit follows by passing the birth-size scaling through almost-sure
convergence. -/
theorem ae_genLimit_eq_size_mul {μ : Measure Ω} {c : Characteristics}
    (h : IsCellDriving c ξ ζ μ) {q x : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (hq0 : 0 < q) (hx : 0 < x) (α : ℝ) :
    (fun w => genLimit α x (ξ w) (ζ w) q) =ᵐ[μ]
      fun w => ENNReal.ofReal (x ^ q) * genLimit α 1 (ξ w) (ζ w) q := by
  filter_upwards [ae_tendsto_genSum_genLimit h hq hneg α hx,
    ae_tendsto_genSum_genLimit h hq hneg α one_pos,
    ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α x q n),
    ae_all_iff.mpr (fun n => ae_genSum_eq_genBirthSum h α 1 q n)] with w hw hw' he he'
  have hg (n : ℕ) : genSum α x (ξ w) (ζ w) q n =
      ENNReal.ofReal (x ^ q) * genSum α 1 (ξ w) (ζ w) q n := by
    rw [he n, he' n, genBirthSum_eq_size_mul hx.le hq0 w (fun u => (h.isDriver u).cadlag w)]
  have hh : Tendsto (fun n => ENNReal.ofReal (x ^ q) * genSum α 1 (ξ w) (ζ w) q n)
      atTop (𝓝 (ENNReal.ofReal (x ^ q) * genLimit α 1 (ξ w) (ζ w) q)) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hw'.2
  simp_rw [hg] at hw
  exact tendsto_nhds_unique hw.2 hh

end GrowthFragmentationMartingales.N19
