/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TaggedPath
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks

public section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

variable {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics} {α x ω : ℝ}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
  {μ : Measure Ω} {P : Measure (Ω × (ℕ → ℕ))}

/-- The event that the leaf passes through a given Ulam address. -/
theorem measurableSet_leafCylinder (n : ℕ) (u : Ulam) :
    MeasurableSet {ℓ : ℕ → ℕ | leafAncestor ℓ n = u} := by
  let f (ℓ : ℕ → ℕ) (i : Fin n) := ℓ i
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  exact hf (Set.to_countable {a : Fin n → ℕ | (List.ofFn a).reverse = u}).measurableSet

private theorem measurable_initialSize (h : IsCellDriving c ξ ζ μ) (u : Ulam) :
    Measurable (fun w => N6.initialSize α x (ξ w) (ζ w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j v ih =>
    have hcell (w : Ω) : cell α x (ξ w) (ζ w) v =
        cellProcess α (N6.initialSize α x (ξ w) (ζ w) v)
          (N4.driverPath (h.isDriver v) w).1 (ζ w v) := by cases v <;> rfl
    simp only [N6.initialSize, hcell]
    exact (N6.measurable_ranked_cellProcess ih (N4.measurable_driverPath (h.isDriver v))
      (h.isDriver v).measurable_lifetime α j).2

private theorem measurable_cell_eval (h : IsCellDriving c ξ ζ μ) (u : Ulam) (t : ℝ≥0) :
    Measurable (fun w => cell α x (ξ w) (ζ w) u t) := by
  have he (w : Ω) : cell α x (ξ w) (ζ w) u =
      cellProcess α (N6.initialSize α x (ξ w) (ζ w) u)
        (N4.driverPath (h.isDriver u) w).1 (ζ w u) := by cases u <;> rfl
  simp only [he]
  exact N6.measurable_cellProcess_eval (measurable_initialSize h u)
    (N4.measurable_driverPath (h.isDriver u)) (h.isDriver u).measurable_lifetime measurable_const α

/-- Each address's birth time is measurable in the underlying driver space. -/
theorem measurable_birthTime (h : IsCellDriving c ξ ζ μ) (u : Ulam) :
    Measurable (fun w => birthTime α x (ξ w) (ζ w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j v ih =>
    have he (w : Ω) : cell α x (ξ w) (ζ w) v =
        cellProcess α (N6.initialSize α x (ξ w) (ζ w) v)
          (N4.driverPath (h.isDriver v) w).1 (ζ w v) := by cases v <;> rfl
    simp only [birthTime, he]
    exact ih.add (N6.measurable_ranked_cellProcess (measurable_initialSize h v)
      (N4.measurable_driverPath (h.isDriver v)) (h.isDriver v).measurable_lifetime α j).1

theorem measurable_cell_eval_generation {n : ℕ} {u : Ulam}
    (hu : u.length ≤ n) (t : ℝ≥0) :
    Measurable[genFiltration α x ξ ζ n] (fun w => cell α x (ξ w) (ζ w) u t) :=
  Measurable.of_comap_le <| le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le t le_rfl

/-- The generation filtration consists of events measurable in the underlying space. -/
theorem genFiltration_le (h : IsCellDriving c ξ ζ μ) (n : ℕ) :
    genFiltration α x ξ ζ n ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup₂_le fun u _ => iSup_le fun t => (measurable_cell_eval h u t).comap_le

/-- The finite-generation tilted law tested against an arbitrary nonnegative measurable
function of the cell history, on one leaf cylinder. -/
theorem lintegral_tiltedCylinder (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    {n : ℕ} {u : Ulam} (hu : u.length = n + 1)
    {F : Ω → ℝ≥0∞} (hF : Measurable[genFiltration α x ξ ζ n] F) :
    (∫⁻ p in {p | leafAncestor p.2 (n + 1) = u}, F p.1 ∂P) =
      ENNReal.ofReal (x ^ (-ω)) * ∫⁻ w,
        (if 0 < cell α x (ξ w) (ζ w) u 0 then
          ENNReal.ofReal (cell α x (ξ w) (ζ w) u 0 ^ ω) else 0) * F w ∂μ := by
  let B := {ℓ : ℕ → ℕ | leafAncestor ℓ (n + 1) = u}
  let C := {p : Ω × (ℕ → ℕ) | p.2 ∈ B}
  let d (w : Ω) := if 0 < cell α x (ξ w) (ζ w) u 0 then
    ENNReal.ofReal (cell α x (ξ w) (ζ w) u 0 ^ ω) else 0
  have hz := measurable_cell_eval (α := α) (x := x) h u 0
  have hd : Measurable d :=
    (hz.pow_const ω).ennreal_ofReal.ite (measurableSet_lt measurable_const hz) measurable_const
  have hle := genFiltration_le (α := α) (x := x) h n
  let k := ENNReal.ofReal (x ^ (-ω))
  let M := (P.restrict C).map Prod.fst
  have hM : M.trim hle = (k • μ.withDensity d).trim hle := by
    apply @Measure.ext Ω (genFiltration α x ξ ζ n)
    intro A hA
    have hA' := hle A hA
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
      Measure.map_apply measurable_fst hA', Measure.restrict_apply (measurable_fst hA'),
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA']
    have hrect : Prod.fst ⁻¹' A ∩ C = A ×ˢ B := by ext p; rfl
    rw [hrect]
    exact hP n A hA u hu
  calc
    _ = ∫⁻ w, F w ∂M := (lintegral_map (hF.mono hle le_rfl) measurable_fst).symm
    _ = ∫⁻ w, F w ∂M.trim hle := (lintegral_trim hle hF).symm
    _ = ∫⁻ w, F w ∂(k • μ.withDensity d).trim hle := by rw [hM]
    _ = ∫⁻ w, F w ∂(k • μ.withDensity d) := lintegral_trim hle hF
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_withDensity_eq_lintegral_mul _ hd (hF.mono hle le_rfl)]
      rfl

/-- Sum the tilted cylinder identity over generation `n + 1`. Each cylinder may
use a different test of the history through generation `n`. -/
theorem lintegral_tiltedGeneration (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (n : ℕ) {F : Ulam → Ω → ℝ≥0∞}
    (hF : ∀ u, Measurable[genFiltration α x ξ ζ n] (F u)) :
    (∫⁻ p, F (leafAncestor p.2 (n + 1)) p.1 ∂P) =
      ∑' u : {u : Ulam // u.length = n + 1},
        ENNReal.ofReal (x ^ (-ω)) * ∫⁻ w,
          (if 0 < cell α x (ξ w) (ζ w) u 0 then
            ENNReal.ofReal (cell α x (ξ w) (ζ w) u 0 ^ ω) else 0) * F u w ∂μ := by
  let I := {u : Ulam // u.length = n + 1}
  let C (u : I) := {p : Ω × (ℕ → ℕ) | leafAncestor p.2 (n + 1) = u.1}
  have hm (u : I) : MeasurableSet (C u) :=
    measurable_snd (measurableSet_leafCylinder (n + 1) u.1)
  have hd : Pairwise (Disjoint on C) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun p (hp : leafAncestor p.2 (n + 1) = u.1)
      (hq : leafAncestor p.2 (n + 1) = v.1) => huv (Subtype.ext (hp.symm.trans hq))
  have hcover : ⋃ u, C u = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨⟨leafAncestor p.2 (n + 1), length_leafAncestor _ _⟩, rfl⟩
  have hsum : Measure.sum (fun u => P.restrict (C u)) = P := by
    rw [← Measure.restrict_iUnion hd hm, hcover, Measure.restrict_univ]
  conv_lhs => rw [← hsum, lintegral_sum_measure]
  apply tsum_congr
  intro u
  rw [show (∫⁻ p in C u, F (leafAncestor p.2 (n + 1)) p.1 ∂P) =
      ∫⁻ p in C u, F u.1 p.1 ∂P from
    setLIntegral_congr_fun (hm u) (fun p hp => by
      change leafAncestor p.2 (n + 1) = u.1 at hp
      rw [hp])]
  exact lintegral_tiltedCylinder h hP u.2 (hF u.1)

/-- Each cell along the selected leaf is alive at the start of its own path. -/
theorem ae_leafAncestor_cell_pos (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P) :
    ∀ᵐ p ∂P, ∀ n : ℕ, 0 < cell α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n) 0 := by
  have hdead {y : Path} {l : ℝ≥0∞} {z : ℝ}
      (hz : cellProcess α z y l 0 ≤ 0) : cellProcess α z y l = 0 := by
    funext t
    by_cases h : 0 < z ∧ ENNReal.ofReal (t * z ^ α) < lampertiTotal α y l
    · have h0 : 0 < z ∧ ENNReal.ofReal ((0 : ℝ≥0) * z ^ α) < lampertiTotal α y l := by
        simpa using And.intro h.1 (bot_le.trans_lt h.2)
      rw [cellProcess, ite_eq_left h0] at hz
      exact ((mul_pos h.1 (Real.exp_pos _)).not_ge hz).elim
    · exact ite_eq_right h
  have hstep (n : ℕ) :
      ∀ᵐ p ∂P, 0 < cell α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n) 0 := by
    rw [ae_iff]
    let I := {v : Ulam // v.length = n + 1}
    let A (v : I) := {w : Ω | cell α x (ξ w) (ζ w) v.1.tail 0 ≤ 0}
    let B (v : I) := {ℓ : ℕ → ℕ | leafAncestor ℓ (n + 1) = v.1}
    have hA' (v : I) : MeasurableSet[genFiltration α x ξ ζ n] (A v) := by
      have hv : v.1.tail.length ≤ n := by
        rw [List.length_tail, v.2, Nat.add_sub_cancel]
      exact measurableSet_le (measurable_cell_eval_generation hv 0) measurable_const
    have hzero (v : I) : P (A v ×ˢ B v) = 0 := by
      rw [hP n (A v) (hA' v) v.1 v.2, mul_eq_zero]
      right
      rw [setLIntegral_congr_fun (s := A v) (f := fun w =>
        if 0 < cell α x (ξ w) (ζ w) v.1 0 then
          ENNReal.ofReal (cell α x (ξ w) (ζ w) v.1 0 ^ ω) else 0)
        (g := fun _ => 0) ?_ ?_]
      · simp
      · exact genFiltration_le h n (A v) (hA' v)
      · intro w hw
        obtain ⟨j, u, hv⟩ : ∃ j u, v.1 = j :: u := by
          cases hv : v.1 with
          | nil => have hl := v.2; simp [hv] at hl
          | cons j u => exact ⟨j, u, rfl⟩
        have hc : cell α x (ξ w) (ζ w) u = 0 := by
          change cell α x (ξ w) (ζ w) v.1.tail 0 ≤ 0 at hw
          rw [hv, List.tail_cons] at hw
          cases u <;> exact hdead hw
        simp [hv, cell, hc, negJumpSize, IsRankedNegJump, negJump, cellProcess]
    have he : {p : Ω × (ℕ → ℕ) | ¬ 0 < cell α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n) 0} =
        ⋃ v, A v ×ˢ B v := by
      ext p
      simp only [mem_ofPred_eq, not_lt, mem_iUnion, mem_prod, A, B]
      constructor
      · intro hp
        exact ⟨⟨leafAncestor p.2 (n + 1), length_leafAncestor _ _⟩,
          by simpa only [leafAncestor_succ, List.tail_cons] using hp, rfl⟩
      · rintro ⟨v, hv, he⟩
        rwa [← he, leafAncestor_succ, List.tail_cons] at hv
    rw [he]
    exact measure_iUnion_null hzero
  exact ae_all_iff.2 hstep

/-- All ancestral birth times of the selected leaf are finite under the tilted law. -/
theorem ae_leafAncestor_birthTime_ne_top (h : IsCellDriving c ξ ζ μ)
    (hP : IsTiltedLaw α x ξ ζ μ ω P) :
    ∀ᵐ p ∂P, ∀ n : ℕ, birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n) ≠ ⊤ := by
  filter_upwards [ae_leafAncestor_cell_pos h hP] with p hp
  intro n
  induction n with
  | zero => simp [birthTime]
  | succ n ih =>
    have hs := hp (n + 1)
    rw [leafAncestor_succ, cell] at hs
    rw [leafAncestor_succ, birthTime]
    refine ENNReal.add_ne_top.mpr ⟨ih, ?_⟩
    intro ht
    have hsize : negJumpSize (cell α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n)) (p.2 n) = 0 := by
      simp [negJumpSize, (mt N6.negJumpTime_ne_top_iff.mpr (not_not_intro ht))]
    simp [hsize, cellProcess] at hs

end GrowthFragmentationMartingales.N21
