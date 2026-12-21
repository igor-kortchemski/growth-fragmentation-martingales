/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section5
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import BGW.Skorokhod.DLocBasic

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open BGW.Skorokhod

namespace GrowthFragmentationMartingales.P52

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {ξ : Ω → Path} {ξ' : Ω' → Path} {θ ρ C : ℝ}

theorem stable_increment_law_eq (hξ : IsStableProcess θ ρ C ξ μ)
    (hξ' : IsStableProcess θ ρ C ξ' μ') {s t : ℝ≥0} (hst : s ≤ t) :
    μ.map (fun ω => ξ ω t - ξ ω s) = μ'.map (fun ω => ξ' ω t - ξ' ω s) := by
  let := hξ.isProbabilityMeasure
  let := hξ'.isProbabilityMeasure
  have hm : Measurable (fun ω => ξ ω t - ξ ω s) := (hξ.measurable t).sub (hξ.measurable s)
  have hm' : Measurable (fun ω => ξ' ω t - ξ' ω s) := (hξ'.measurable t).sub (hξ'.measurable s)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    integral_map hm'.aemeasurable (by fun_prop)]
  have he (x : ℝ) : Complex.exp ((u : ℂ) * x * Complex.I) =
      Complex.exp (Complex.I * u * x) := by congr 1; ring
  simp_rw [he, Complex.ofReal_sub]
  rw [hξ.charFun s t hst u, hξ'.charFun s t hst u]

private theorem reconstruction_map {s : Finset ℝ≥0} {k : ℕ}
    {v : Fin (k + 1) → ℝ≥0} {idx : s → Fin (k + 1)}
    (hξ : IsStableProcess θ ρ C ξ μ) (hv : Monotone v) (hv0 : v 0 = 0)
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

/-- The joint law at finitely many times is determined by the increment laws and the zero start. -/
private theorem finiteDimensionalLaw_eq (hξ : IsStableProcess θ ρ C ξ μ) (hξ' : IsStableProcess θ ρ C ξ' μ')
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
  exact stable_increment_law_eq hξ hξ' h
/-- Stable processes with the same parameters have the same law on the evaluation σ-algebra. -/
theorem stablePathLaw_eq (hξ : IsStableProcess θ ρ C ξ μ) (hξ' : IsStableProcess θ ρ C ξ' μ') : μ.map ξ = μ'.map ξ' := by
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

/-- The centered future has the original stable law. -/
theorem stable_shift (hξ : IsStableProcess θ ρ C ξ μ) (a : ℝ≥0) :
    IsStableProcess θ ρ C (fun ω s => ξ ω (a + s) - ξ ω a) μ := by
  refine ⟨hξ.isProbabilityMeasure, fun s => (hξ.measurable _).sub (hξ.measurable _),
    fun ω => (DLoc.shift a ⟨ξ ω, hξ.cadlag ω⟩).2, fun ω => by simp, ?_, ?_⟩
  · intro n u hu
    apply (hξ.indep n (fun i => a + u i) (fun _ _ hij => add_le_add_right (hu hij) a)).congr
    intro i
    exact ae_of_all _ fun ω => by dsimp; ring
  · intro s t hst q
    have he (ω : Ω) : ((ξ ω (a + t) - ξ ω a : ℝ) : ℂ) - (ξ ω (a + s) - ξ ω a : ℝ) =
        (ξ ω (a + t) : ℂ) - (ξ ω (a + s) : ℂ) := by push_cast; ring
    simp_rw [he]
    rw [hξ.charFun _ _ (add_le_add_right hst a) q]
    push_cast
    ring_nf

private theorem isCadlag_comp_strictMono {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {φ : ℝ≥0 → ℝ≥0} (hφ : Continuous φ) (hmono : StrictMono φ) :
    IsCadlag (fun t => f (φ t)) := by
  constructor
  · intro t
    have hmap : MapsTo φ (Set.Ioi t) (Set.Ioi (φ t)) := fun _ hu => hmono hu
    exact (hf.isRightContinuous (φ t)).comp
      hφ.continuousAt.continuousWithinAt hmap
  · intro t
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (φ t)
    have hleft : Tendsto φ (𝓝[Set.Iio t] t) (𝓝[Set.Iio (φ t)] (φ t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hφ.continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hmono hu
    exact ⟨l, hl.comp hleft⟩

/-- Stable self-similarity, stated as equality of parameters of the scaled process. -/
theorem stable_rescale (hξ : IsStableProcess θ ρ C ξ μ) {x : ℝ} (hx : 0 < x) :
    IsStableProcess θ ρ C (fun ω t => x * ξ ω (t * (x ^ (-θ)).toNNReal)) μ := by
  let a := (x ^ (-θ)).toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx _)
  have hca : (a : ℝ) = x ^ (-θ) := Real.coe_toNNReal _ (Real.rpow_nonneg hx.le _)
  refine ⟨hξ.isProbabilityMeasure, fun t => (hξ.measurable _).const_mul x, ?_,
    fun ω => by simp [hξ.zero], ?_, ?_⟩
  · intro ω
    have htime : IsCadlag (fun t : ℝ≥0 => ξ ω (t * a)) :=
      isCadlag_comp_strictMono (hξ.cadlag ω) (continuous_id.mul_const a)
        (fun _ _ h => mul_lt_mul_of_pos_right h ha)
    exact htime.continuous_comp (continuous_const.mul continuous_id)
  · intro n u hu
    have hmono : Monotone (fun i => u i * a) := fun i j h => mul_le_mul_of_nonneg_right (hu h) ha.le
    apply ((hξ.indep n (fun i => u i * a) hmono).comp (fun _ v => x * v)
      (fun _ => by fun_prop)).congr
    intro i
    exact ae_of_all _ fun ω => mul_sub _ _ _
  · intro s t hst l
    have he (ω : Ω) : Complex.I * l * ((x * ξ ω (t * a) : ℝ) - (x * ξ ω (s * a) : ℝ)) =
        Complex.I * (x * l : ℝ) * (ξ ω (t * a) - ξ ω (s * a)) := by push_cast; ring
    change (∫ ω, Complex.exp (Complex.I * l * ((x * ξ ω (t * a) : ℝ) -
      (x * ξ ω (s * a) : ℝ))) ∂μ) = _
    simp_rw [he]
    rw [hξ.charFun _ _ (mul_le_mul_of_nonneg_right hst ha.le) (x * l)]
    have hs : SignType.sign (x * l) = SignType.sign l := by
      rw [sign_mul, sign_pos hx, one_mul]
    rw [hs, abs_mul, abs_of_pos hx, Real.mul_rpow hx.le (abs_nonneg _)]
    congr 2
    push_cast
    rw [hca, Real.rpow_neg hx.le]
    rw [Complex.ofReal_inv]
    field_simp [show (↑(x ^ θ) : ℂ) ≠ 0 by exact_mod_cast (Real.rpow_pos_of_pos hx θ).ne']

end GrowthFragmentationMartingales.P52
