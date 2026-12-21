/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import GrowthFragmentationMartingales.Proofs.Jumps.IncrementLaw
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.Floor

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace GrowthFragmentationMartingales.N21

private noncomputable def pairTransform (M : Measure (ℝ × ℝ)) (a b : ℝ) : ℝ :=
  ∫ p, Real.exp (a * p.1 + b * p.2) ∂M

/-- A positive two-variable Laplace transform on an open rectangle determines
the joint law. Tilt at an interior point to use one-dimensional transforms
of continuous linear projections. -/
private theorem eq_of_pairTransform {M M' : Measure (ℝ × ℝ)} [IsProbabilityMeasure M]
    [IsProbabilityMeasure M'] {r : ℝ} (hr : 0 < r)
    (he : ∀ a ∈ Ioo 0 r, ∀ b < (0 : ℝ), pairTransform M a b = pairTransform M' a b)
    (hp : ∀ a ∈ Ioo 0 r, ∀ b < (0 : ℝ), 0 < pairTransform M a b) :
    M = M' := by
  let f (p : ℝ × ℝ) := r / 2 * p.1 + (-1) * p.2
  have ha : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  have hmass := hp (r / 2) ha (-1) (by norm_num)
  have heMass := he (r / 2) ha (-1) (by norm_num)
  have hi : Integrable (fun p => Real.exp (f p)) M := by
    by_contra hn
    exact hmass.ne' (integral_undef hn)
  have hi' : Integrable (fun p => Real.exp (f p)) M' := by
    by_contra hn
    exact hmass.ne' (heMass.trans (integral_undef hn))
  have := isProbabilityMeasure_tilted hi
  have := isProbabilityMeasure_tilted hi'
  have ht : M.tilted f = M'.tilted f := by
    apply Measure.ext_of_charFunDual
    funext L
    let a := L (1, 0)
    let b := L (0, 1)
    have hL (p : ℝ × ℝ) : L p = a * p.1 + b * p.2 := by
      have h : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [h, map_add, map_smul, map_smul]
      simp [a, b, mul_comm]
    let U := {q : ℝ | r / 2 + q * a ∈ Ioo 0 r ∧ -1 + q * b < 0}
    have hU : IsOpen U := (isOpen_Ioo.preimage (by fun_prop :
      Continuous (fun q : ℝ => r / 2 + q * a))).inter
      (isOpen_Iio.preimage (by fun_prop : Continuous (fun q : ℝ => -1 + q * b)))
    have h0 : (0 : ℝ) ∈ U := by simpa [U] using ha
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    have hδ : 0 < ε / 2 := by linarith
    have hparams (q : ℝ) (hq : q ∈ Icc 0 (ε / 2)) : q ∈ U := by
      apply hεU
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.1]
      linarith [hq.2]
    have hmgf (K : Measure (ℝ × ℝ)) (q : ℝ) :
        mgf L (K.tilted f) q = pairTransform K (r / 2 + q * a) (-1 + q * b) /
          pairTransform K (r / 2) (-1) := by
      rw [mgf, integral_exp_tilted]
      congr 1
      unfold pairTransform
      congr 1
      funext p
      rw [Pi.add_apply, hL]
      congr 1
      dsimp [f]
      ring
    have hside : EqOn (mgf L (M.tilted f)) (mgf L (M'.tilted f)) (Icc 0 (ε / 2)) := by
      intro q hq
      have hqu := hparams q hq
      rw [hmgf, hmgf, heMass, he _ hqu.1 _ hqu.2]
    have hpos (q : ℝ) (hq : q ∈ Icc 0 (ε / 2)) : 0 < mgf L (M.tilted f) q := by
      have hqu := hparams q hq
      rw [hmgf]
      exact div_pos (hp _ hqu.1 _ hqu.2) hmass
    simpa [charFunDual_apply, complexMGF, mul_comm] using
      N4.complexMGF_eq_imaginary_of_mgf L.continuous.measurable L.continuous.measurable
        hδ hside hpos 1
  rw [← tilted_neg_same hi, ← tilted_neg_same hi', ht]

private theorem measurable_markedEval {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {ω : ℝ} {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ}
    (h : IsMarkedDriver c ω η N ν) (t : ℝ≥0) :
    Measurable (fun v => (η v t, (N v t : ℝ))) :=
  (h.measurable t).prodMk ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (h.measurable_count t))

private theorem markedTransform_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {ω : ℝ} {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ}
    (h : IsMarkedDriver c ω η N ν) {s t : ℝ≥0} (hst : s ≤ t)
    {a b : ℝ} (ha : 0 ≤ a) (haf : c.kappa (a + ω) ≠ ⊤) (hb : b ≤ 0) :
    pairTransform (ν.map (fun v => (η v t - η v s, (N v t : ℝ) - N v s))) a b =
      Real.exp (((t : ℝ) - s) * ((c.kappa (a + ω)).toReal +
        (Real.exp b - 1) * (c.daughterIntegral (a + ω)).toReal)) := by
  have hm : Measurable (fun v => (η v t - η v s, (N v t : ℝ) - N v s)) :=
    (measurable_markedEval h t).sub (measurable_markedEval h s)
  rw [pairTransform, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [Real.exp_add]
  convert h.transform s t hst a ha haf (Real.exp b) (Real.exp_pos b).le
    (Real.exp_le_one_iff.mpr hb) using 2
  funext v
  rw [← Nat.cast_sub (h.count_mono v hst), mul_comm b, Real.exp_nat_mul]

/-- The two-dimensional increment law is determined by the marked transform. -/
theorem markedDriver_incrementLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {ν' : Measure Ω'} {c : Characteristics} {ω : ℝ}
    {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ} {η' : Ω' → Path} {N' : Ω' → ℝ≥0 → ℕ}
    (hc : c.IsAdmissible ω) (h : IsMarkedDriver c ω η N ν) (h' : IsMarkedDriver c ω η' N' ν')
    {s t : ℝ≥0} (hst : s ≤ t) :
    ν.map (fun v => (η v t - η v s, (N v t : ℝ) - N v s)) =
      ν'.map (fun v => (η' v t - η' v s, (N' v t : ℝ) - N' v s)) := by
  let := h.isProbabilityMeasure
  let := h'.isProbabilityMeasure
  have hm : Measurable (fun v => (η v t - η v s, (N v t : ℝ) - N v s)) :=
    (measurable_markedEval h t).sub (measurable_markedEval h s)
  have hm' : Measurable (fun v => (η' v t - η' v s, (N' v t : ℝ) - N' v s)) :=
    (measurable_markedEval h' t).sub (measurable_markedEval h' s)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr h.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).mpr h'.isProbabilityMeasure
  obtain ⟨a, b, hω, hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc.2.2.1
  let r := b - ω
  have hr : 0 < r := sub_pos.mpr hω.2
  have hfin (q : ℝ) (hq : q ∈ Ioo 0 r) : c.kappa (q + ω) ≠ ⊤ :=
    hh ⟨by linarith [hω.1, hq.1], by linarith [hq.2]⟩
  apply eq_of_pairTransform hr
  · intro q hq d hd
    rw [markedTransform_eq h hst hq.1.le (hfin q hq) hd.le,
      markedTransform_eq h' hst hq.1.le (hfin q hq) hd.le]
  · intro q hq d hd
    rw [markedTransform_eq h hst hq.1.le (hfin q hq) hd.le]
    exact Real.exp_pos _

private theorem map_marked_reconstruction {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {c : Characteristics} {ω : ℝ} {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ}
    (h : IsMarkedDriver c ω η N ν) {S : Finset ℝ≥0} {k : ℕ}
    {v : Fin (k + 1) → ℝ≥0} (hv : Monotone v) (hv0 : v 0 = 0)
    {idx : S → Fin (k + 1)} (hend : ∀ q : S, v (idx q) = q.val) :
    ν.map (fun p (q : S) => (η p q, (N p q : ℝ))) =
      (Measure.pi fun i : Fin k =>
        ν.map (fun p => (η p (v i.succ) - η p (v i.castSucc),
          (N p (v i.succ) : ℝ) - N p (v i.castSucc)))).map
        (fun z q => ∑ j : Fin (idx q).val, z ⟨j.val, by have := (idx q).isLt; omega⟩) := by
  let Z (t : ℝ≥0) (p : Ω) : ℝ × ℝ := (η p t, N p t)
  let inc (p : Ω) (i : Fin k) := Z (v i.succ) p - Z (v i.castSucc) p
  let recon (z : Fin k → ℝ × ℝ) (q : S) :=
    ∑ j : Fin (idx q).val, z ⟨j.val, by have := (idx q).isLt; omega⟩
  have hrec : Measurable recon := Measurable.of_eval fun _ => by
    dsimp only [recon]
    fun_prop
  have hinc (i : Fin k) : Measurable (fun p => inc p i) :=
    (measurable_markedEval h _).sub (measurable_markedEval h _)
  have he : (fun p (q : S) => Z q p) =ᵐ[ν] recon ∘ inc := by
    refine ae_of_all _ fun p => ?_
    funext q
    let g (j : ℕ) := Z (v ⟨min j k, by omega⟩) p
    have hg (j : ℕ) (hj : j ≤ k) : g j = Z (v ⟨j, by omega⟩) p :=
      congrArg (fun i => Z (v i) p) (Fin.ext (min_eq_left hj))
    have hi : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
    have hsum : recon (inc p) q = ∑ j ∈ Finset.range (idx q).val, (g (j + 1) - g j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hg (j.val + 1) (by omega), hg j.val (by omega)]
      rfl
    change Z q p = recon (inc p) q
    have hg0 : g 0 = Z (v 0) p := hg 0 (Nat.zero_le k)
    rw [hsum, Finset.sum_range_sub, hg _ hi, hg0, hend q, hv0]
    have hz : Z 0 p = 0 := by simp [Z, h.zero, h.count_zero]
    rw [hz, sub_zero]
  let := h.isProbabilityMeasure
  change ν.map (fun p (q : S) => Z q p) =
    (Measure.pi fun i : Fin k => ν.map (fun p => inc p i)).map recon
  rw [Measure.map_congr he, ← Measure.map_map hrec (Measurable.of_eval hinc)]
  exact congrArg (fun m => m.map recon)
    ((h.indep k v hv).map_fun_eq_pi_map (fun i => (hinc i).aemeasurable))

private theorem markedDriver_projectionLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {ν' : Measure Ω'} {c : Characteristics} {ω : ℝ}
    {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ} {η' : Ω' → Path} {N' : Ω' → ℝ≥0 → ℕ}
    (hc : c.IsAdmissible ω) (h : IsMarkedDriver c ω η N ν) (h' : IsMarkedDriver c ω η' N' ν')
    (S : Finset ℝ≥0) :
    ν.map (fun p (t : S) => (η p t, (N p t : ℝ))) =
      ν'.map (fun p (t : S) => (η' p t, (N' p t : ℝ))) := by
  classical
  let R := insert (0 : ℝ≥0) S
  let k := R.card - 1
  have hR : 0 < R.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  have hk : R.card = k + 1 := by dsimp [k]; omega
  let e : Fin (k + 1) ≃o R := R.orderIsoOfFin hk
  let v : Fin (k + 1) → ℝ≥0 := fun i => (e i).val
  have hv : Monotone v := e.monotone
  have hv0 : v 0 = 0 := by
    let iz : R := ⟨0, Finset.mem_insert_self _ _⟩
    have hmin := hv (Fin.zero_le (e.symm iz))
    have he : v (e.symm iz) = 0 := congrArg Subtype.val (e.apply_symm_apply iz)
    rw [he] at hmin
    exact le_antisymm hmin zero_le
  let idx (q : S) : Fin (k + 1) := e.symm ⟨q, Finset.mem_insert_of_mem q.2⟩
  have hend (q : S) : v (idx q) = q.val := congrArg Subtype.val (e.apply_symm_apply _)
  rw [map_marked_reconstruction h hv hv0 hend, map_marked_reconstruction h' hv hv0 hend]
  congr 1
  apply congrArg Measure.pi
  funext i
  exact markedDriver_incrementLaw_eq hc h h' (hv (Fin.castSucc_le_succ i))

/-- The law of any admissible marked driver on the evaluation sigma-field
is determined by its joint transform. -/
theorem markedDriver_pathLaw_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {ν' : Measure Ω'} {c : Characteristics} {ω : ℝ}
    {η : Ω → Path} {N : Ω → ℝ≥0 → ℕ} {η' : Ω' → Path} {N' : Ω' → ℝ≥0 → ℕ}
    (hc : c.IsAdmissible ω) (h : IsMarkedDriver c ω η N ν) (h' : IsMarkedDriver c ω η' N' ν') :
    ν.map (fun p t => (η p t, N p t)) = ν'.map (fun p t => (η' p t, N' p t)) := by
  let := h.isProbabilityMeasure
  let Z (p : Ω) (t : ℝ≥0) := (η p t, (N p t : ℝ))
  let Z' (p : Ω') (t : ℝ≥0) := (η' p t, (N' p t : ℝ))
  have hm : Measurable Z := Measurable.of_eval (measurable_markedEval h)
  have hm' : Measurable Z' := Measurable.of_eval (measurable_markedEval h')
  let P (S : Finset ℝ≥0) := ν.map (fun p (t : S) => Z p t)
  have (S : Finset ℝ≥0) : IsProbabilityMeasure (P S) := by
    dsimp [P]
    infer_instance
  have hp : IsProjectiveLimit (ν.map Z) P := by
    intro S
    rw [Measure.map_map (Measurable.of_eval (fun _ => by fun_prop)) hm]
    rfl
  have hp' : IsProjectiveLimit (ν'.map Z') P := by
    intro S
    rw [Measure.map_map (Measurable.of_eval (fun _ => by fun_prop)) hm']
    exact (markedDriver_projectionLaw_eq hc h h' S).symm
  let recover (z : ℝ≥0 → ℝ × ℝ) (t : ℝ≥0) := ((z t).1, ⌊(z t).2⌋₊)
  have hr : Measurable recover := Measurable.of_eval fun t =>
    (measurable_pi_apply t).fst.prodMk (Nat.measurable_floor.comp (measurable_pi_apply t).snd)
  have he := congrArg (fun m => m.map recover) (hp.unique hp')
  rw [Measure.map_map hr hm, Measure.map_map hr hm'] at he
  simpa [recover, Z, Z', Function.comp_def] using he

end GrowthFragmentationMartingales.N21
