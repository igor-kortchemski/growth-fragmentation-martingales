/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.Shift
public import GrowthFragmentationMartingales.Proofs.Jumps.IncrementLaw
public import Mathlib.MeasureTheory.Constructions.Projective

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

open N4

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
  {ξ : Ω → Path} {ξ' : Ω' → Path} {ζ : Ω → ℝ≥0∞} {ζ' : Ω' → ℝ≥0∞}

private theorem reconstruction_map {s : Finset ℝ≥0} {k : ℕ}
    {v : Fin (k + 1) → ℝ≥0} {idx : s → Fin (k + 1)}
    (hξ : IsDriver c ξ ζ μ) (hv : Monotone v) (hv0 : v 0 = 0)
    (hend : ∀ q : s, v (idx q) = q.val) :
    μ.map (fun ω (q : s) => ξ ω q) =
      (Measure.pi fun i : Fin k =>
        μ.map (fun ω => ξ ω (v i.succ) - ξ ω (v i.castSucc))).map
        (fun x q => ∑ j : Fin (idx q).val, x ⟨j.val, by have := (idx q).isLt; omega⟩) := by
  let recon (x : Fin k → ℝ) (q : s) :=
    ∑ j : Fin (idx q).val, x ⟨j.val, by have := (idx q).isLt; omega⟩
  have hrec : Measurable recon := Measurable.of_eval fun _ => by
    dsimp only [recon]
    fun_prop
  let inc (ω : Ω) (i : Fin k) := ξ ω (v i.succ) - ξ ω (v i.castSucc)
  have hinc (i : Fin k) : Measurable (fun ω => inc ω i) :=
    (hξ.measurable _).sub (hξ.measurable _)
  have hae : (fun ω (q : s) => ξ ω q) =ᵐ[μ] recon ∘ inc := by
    refine ae_of_all _ fun ω => ?_
    funext q
    let g (j : ℕ) := ξ ω (v ⟨min j k, by omega⟩)
    have hg (j : ℕ) (hj : j ≤ k) : g j = ξ ω (v ⟨j, by omega⟩) :=
      congrArg (fun i => ξ ω (v i)) (Fin.ext (min_eq_left hj))
    have hi : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
    have hsum : recon (inc ω) q = ∑ j ∈ Finset.range (idx q).val, (g (j + 1) - g j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hg (j.val + 1) (by omega), hg j.val (by omega)]
      rfl
    change ξ ω q = recon (inc ω) q
    have hg0 : g 0 = ξ ω (v 0) := hg 0 (Nat.zero_le k)
    rw [hsum, Finset.sum_range_sub, hg _ hi, hg0, hend q, hv0, hξ.zero, sub_zero]
  rw [Measure.map_congr hae, ← Measure.map_map hrec (Measurable.of_eval hinc)]
  exact congrArg (fun m => m.map recon)
    ((hξ.indep k v hv).map_fun_eq_pi_map (fun i => (hinc i).aemeasurable))

private theorem map_marginal_eq (hξ : IsDriver c ξ ζ μ) (hξ' : IsDriver c ξ' ζ' μ')
    (t : ℝ≥0) : μ.map (fun ω => ξ ω t) = μ'.map (fun ω => ξ' ω t) := by
  have hm := (Measure.isProbabilityMeasure_map_iff (hξ.measurable t).aemeasurable).2
    hξ.isProbabilityMeasure
  have hm' := (Measure.isProbabilityMeasure_map_iff (hξ'.measurable t).aemeasurable).2
    hξ'.isProbabilityMeasure
  apply Measure.ext_of_charFun
  funext u
  have h := charFun_map_increment hξ (s := 0) (t := t) zero_le u
  have h' := charFun_map_increment hξ' (s := 0) (t := t) zero_le u
  simpa only [hξ.zero, hξ'.zero, sub_zero] using h.trans h'.symm

/-- The joint law at finitely many times is determined by the increment laws and the zero start. -/
private theorem finiteDimensionalLaw_eq (hξ : IsDriver c ξ ζ μ) (hξ' : IsDriver c ξ' ζ' μ')
    (s : Finset ℝ≥0) :
    μ.map (fun ω (q : s) => ξ ω q) = μ'.map (fun ω (q : s) => ξ' ω q) := by
  classical
  let r := insert (0 : ℝ≥0) s
  let k := r.card - 1
  have hr : 0 < r.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  have hk : r.card = k + 1 := by dsimp [k]; omega
  let e : Fin (k + 1) ≃o r := r.orderIsoOfFin hk
  let v : Fin (k + 1) → ℝ≥0 := fun i => (e i).val
  have hv : Monotone v := e.monotone
  have hv0 : v 0 = 0 := by
    let iz : r := ⟨0, Finset.mem_insert_self _ _⟩
    have hmin := hv (Fin.zero_le (e.symm iz))
    have he : v (e.symm iz) = 0 := congrArg Subtype.val (e.apply_symm_apply iz)
    rw [he] at hmin
    exact le_antisymm hmin zero_le
  let idx (q : s) : Fin (k + 1) := e.symm ⟨q, Finset.mem_insert_of_mem q.2⟩
  have hend (q : s) : v (idx q) = q.val := congrArg Subtype.val (e.apply_symm_apply _)
  refine (reconstruction_map hξ hv hv0 hend).trans
    (Eq.trans ?_ (reconstruction_map hξ' hv hv0 hend).symm)
  congr 1
  apply congrArg Measure.pi
  funext i
  have h := hv (Fin.castSucc_le_succ i)
  rw [map_increment_eq_marginal hξ h, map_increment_eq_marginal hξ' h]
  exact map_marginal_eq hξ hξ' _

/-- Drivers with the same characteristics have the same law on the evaluation σ-algebra. -/
theorem driverPathLaw_eq (hξ : IsDriver c ξ ζ μ) (hξ' : IsDriver c ξ' ζ' μ') : μ.map ξ = μ'.map ξ' := by
  let := hξ.isProbabilityMeasure
  have hm := measurable_pi_iff.mpr hξ.measurable
  have hm' := measurable_pi_iff.mpr hξ'.measurable
  let P (s : Finset ℝ≥0) := μ.map (fun ω (q : s) => ξ ω q)
  have (s : Finset ℝ≥0) : IsProbabilityMeasure (P s) := by
    dsimp [P]
    infer_instance
  have hp : IsProjectiveLimit (μ.map ξ) P := by
    intro s
    rw [Measure.map_map (Measurable.of_eval (fun _ => by fun_prop)) hm]
    rfl
  have hp' : IsProjectiveLimit (μ'.map ξ') P := by
    intro s
    rw [Measure.map_map (Measurable.of_eval (fun _ => by fun_prop)) hm']
    exact (finiteDimensionalLaw_eq hξ hξ' s).symm
  exact hp.unique hp'

end GrowthFragmentationMartingales.N6
