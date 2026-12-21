/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableAtoms
public import BGW.StableTrees.StablePassageSubordinatorPath
public import Mathlib.Probability.Independence.Process.Basic

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {θ ρ C : ℝ}

private noncomputable def levyInitialSum {n : ℕ} (a : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if i.succ ≤ a then x i else 0

private noncomputable def levyIntervalSum {n : ℕ} (a b : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if a ≤ i.castSucc ∧ i.succ ≤ b then x i else 0

private lemma levyInitialSum_apply {n : ℕ} (a : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    levyInitialSum a (fun i => f i.succ - f i.castSucc) = f a - f 0 := by
  classical
  induction a using Fin.cases with
  | zero => simp [levyInitialSum]
  | succ a =>
      have hsum : levyInitialSum a.succ (fun i => f i.succ - f i.castSucc) =
          ∑ i ≤ a, (f i.succ - f i.castSucc) := by
        simp [levyInitialSum, Fin.succ_le_succ_iff, Finset.sum_ite,
          Finset.filter_ge_eq_Iic]
      rw [hsum, Fin.sum_Iic_sub]

private lemma levyIntervalSum_eq {n : ℕ} (a b : Fin (n + 1)) (hab : a ≤ b)
    (x : Fin n → ℝ) :
    levyIntervalSum a b x = levyInitialSum b x - levyInitialSum a x := by
  classical
  simp only [levyIntervalSum, levyInitialSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Fin.succ_le_or_le_castSucc a i with hia | hai
  · have hib : i.succ ≤ b := hia.trans hab
    have hna : ¬a ≤ i.castSucc :=
      not_le_of_gt (lt_of_lt_of_le Fin.castSucc_lt_succ hia)
    simp [hia, hib, hna]
  · have hna : ¬i.succ ≤ a := by
      intro hia
      exact (not_lt_of_ge hia) (lt_of_le_of_lt hai Fin.castSucc_lt_succ)
    by_cases hib : i.succ ≤ b
    · simp [hai, hib, hna]
    · simp [hai, hib, hna]

private theorem indepFun_finset_eval_shift
    (hξ : IsStableProcess θ ρ C ξ μ) (T : ℝ≥0)
    (I : Finset (Set.Iic T)) (J : Finset ℝ≥0) :
    IndepFun (fun (ω : Ω) (i : I) => ξ ω (i : ℝ≥0))
      (fun (ω : Ω) (j : J) => ξ ω (T + j.1) - ξ ω T) μ := by
  classical
  let U : Finset ℝ≥0 := ({0, T} ∪ I.image (fun i : Set.Iic T => (i : ℝ≥0))) ∪
    J.image (fun j => T + j)
  have h0U : 0 ∈ U := by simp [U]
  have hTU : T ∈ U := by simp [U]
  have hIU (i : Set.Iic T) (hi : i ∈ I) : i.1 ∈ U := by
    simp only [U]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  have hJU (j : ℝ≥0) (hj : j ∈ J) : T + j ∈ U := by
    simp only [U]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hUcard : 0 < U.card := Finset.card_pos.mpr ⟨0, h0U⟩
  let n := U.card - 1
  have hcard : U.card = n + 1 := by
    dsimp [n]
    omega
  let t : Fin (n + 1) → ℝ≥0 := fun i => U.orderEmbOfFin hcard i
  have ht : StrictMono t := by
    intro i j hij
    exact (U.orderEmbOfFin hcard).strictMono hij
  let index (x : ℝ≥0) (hx : x ∈ U) : Fin (n + 1) :=
    (U.orderIsoOfFin hcard).symm ⟨x, hx⟩
  let a : I → Fin (n + 1) := fun i => index (i : ℝ≥0) (hIU i.1 i.2)
  let b : J → Fin (n + 1) := fun j => index (T + j.1) (hJU j.1 j.2)
  let aT : Fin (n + 1) := index T hTU
  have ht_index (x : ℝ≥0) (hx : x ∈ U) : t (index x hx) = x := by
    change ((U.orderIsoOfFin hcard) ((U.orderIsoOfFin hcard).symm ⟨x, hx⟩) : U).1 = x
    rw [OrderIso.apply_symm_apply]
  have ht_a (i : I) : t (a i) = (i : ℝ≥0) := ht_index _ _
  have ht_b (j : J) : t (b j) = T + j.1 := ht_index _ _
  have ht_aT : t aT = T := ht_index _ _
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have hle : t 0 ≤ t (index 0 h0U) := ht.monotone (Fin.zero_le _)
      rw [ht_index] at hle
      exact hle
    · exact bot_le
  let A : Set (Fin n) := {i | i.succ ≤ aT}
  let B : Set (Fin n) := {i | aT ≤ i.castSucc}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro i hiA hiB
    exact (not_lt_of_ge hiA) (lt_of_le_of_lt hiB Fin.castSucc_lt_succ)
  let inc : Ω → Fin n → ℝ := fun ω i => ξ ω (t i.succ) - ξ ω (t i.castSucc)
  have hinc (i : Fin n) : Measurable (fun ω => inc ω i) :=
    (hξ.measurable _).sub (hξ.measurable _)
  have hind : iIndepFun (fun i ω => inc ω i) μ := hξ.indep n t ht.monotone
  have hbase : IndepFun (fun ω (i : A) => inc ω i) (fun ω (i : B) => inc ω i) μ :=
    hind.indepFun_set A B hAB hinc
  let pa : (A → ℝ) → (I → ℝ) := fun x i =>
    levyInitialSum (a i) (fun k => if hk : k ∈ A then x ⟨k, hk⟩ else 0)
  let fu : (B → ℝ) → (J → ℝ) := fun x j =>
    levyIntervalSum aT (b j) (fun k => if hk : k ∈ B then x ⟨k, hk⟩ else 0)
  have hpa : Measurable pa := by
    apply Measurable.of_eval
    intro i
    simp only [pa, levyInitialSum]
    fun_prop
  have hfu : Measurable fu := by
    apply Measurable.of_eval
    intro j
    simp only [fu, levyIntervalSum]
    fun_prop
  have hpast : (fun ω => pa (fun i : A => inc ω i)) =ᵐ[μ]
      (fun (ω : Ω) (i : I) => ξ ω (i : ℝ≥0)) := by
    apply ae_of_all
    intro ω
    funext i
    have hai : a i ≤ aT := by
      apply ht.le_iff_le.mp
      rw [ht_a, ht_aT]
      exact i.1.2
    have hsum : levyInitialSum (a i)
        (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) =
        levyInitialSum (a i) (inc ω) := by
      unfold levyInitialSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hka : k.succ ≤ a i
      · have hkA : k ∈ A := hka.trans hai
        simp [hkA, hka]
      · simp [hka]
    change levyInitialSum (a i)
      (fun k => if hk : k ∈ A then (fun q : A => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum]
    change levyInitialSum (a i) (fun k => ξ ω (t k.succ) - ξ ω (t k.castSucc)) = _
    rw [levyInitialSum_apply (a i) (fun q => ξ ω (t q)), ht0, ht_a, hξ.zero, sub_zero]
  have hfuture : (fun ω => fu (fun i : B => inc ω i)) =ᵐ[μ]
      (fun (ω : Ω) (j : J) => ξ ω (T + j.1) - ξ ω T) := by
    filter_upwards [] with ω
    funext j
    have hab : aT ≤ b j := by
      apply ht.le_iff_le.mp
      rw [ht_aT, ht_b]
      exact le_self_add
    have hsum : levyIntervalSum aT (b j)
        (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) =
        levyIntervalSum aT (b j) (inc ω) := by
      unfold levyIntervalSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkb : aT ≤ k.castSucc ∧ k.succ ≤ b j
      · have hkB : k ∈ B := hkb.1
        simp [hkB, hkb]
      · simp [hkb]
    change levyIntervalSum aT (b j)
      (fun k => if hk : k ∈ B then (fun q : B => inc ω q) ⟨k, hk⟩ else 0) = _
    rw [hsum, levyIntervalSum_eq _ _ hab]
    change levyInitialSum (b j) (fun k => ξ ω (t k.succ) - ξ ω (t k.castSucc)) -
      levyInitialSum aT (fun k => ξ ω (t k.succ) - ξ ω (t k.castSucc)) = _
    rw [levyInitialSum_apply (b j) (fun q => ξ ω (t q)),
      levyInitialSum_apply aT (fun q => ξ ω (t q)), ht_b, ht_aT]
    rw [ht0]
    ring
  exact (hbase.comp hpa hfu).congr hpast hfuture

/-- The centered future is independent of all coordinates up to the deterministic split time. -/
theorem indepFun_process_shift
    (hξ : IsStableProcess θ ρ C ξ μ) (T : ℝ≥0) :
    IndepFun (fun (ω : Ω) (s : Set.Iic T) => ξ ω s)
      (fun (ω : Ω) (u : ℝ≥0) => ξ ω (T + u) - ξ ω T) μ := by
  let := hξ.isProbabilityMeasure
  apply IndepFun.process_indepFun_process
    (X := fun (s : Set.Iic T) (ω : Ω) => ξ ω s)
    (Y := fun (u : ℝ≥0) (ω : Ω) => ξ ω (T + u) - ξ ω T)
    (fun s => hξ.measurable (s : ℝ≥0))
    (fun u => (hξ.measurable (T + u)).sub (hξ.measurable T))
  intro I J
  exact indepFun_finset_eval_shift hξ T I J

/-- The stable sample as a measurable càdlàg path. -/
@[expose] def stableCadlagPath (hξ : IsStableProcess θ ρ C ξ μ) (ω : Ω) : DLoc :=
  ⟨ξ ω, hξ.cadlag ω⟩

theorem measurable_stableCadlagPath (hξ : IsStableProcess θ ρ C ξ μ) :
    Measurable (stableCadlagPath hξ) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (stableCadlagPath hξ)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (hξ.measurable t).comap_le

private lemma bddBelow_future_range (f : DLoc) (s t : ℝ≥0) :
    BddBelow (Set.range (fun u : Set.Iic t => f.1 (s + u))) := by
  apply (bddBelow_runningInf_range f (s + t)).mono
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨s + u, add_le_add le_rfl u.2⟩, rfl⟩

private lemma runningInfLoc_shift (f : DLoc) (s t : ℝ≥0) :
    runningInfLoc (DLoc.shift s f) t =
      (⨅ u : Set.Iic t, f.1 (s + u)) - f.1 s := by
  let A : ℝ := ⨅ u : Set.Iic t, f.1 (s + u)
  have hA (u : Set.Iic t) : A ≤ f.1 (s + u) :=
    ciInf_le (bddBelow_future_range f s t) u
  apply le_antisymm
  · apply le_of_forall_gt
    intro a ha
    have ha' : A < a + f.1 s := by linarith
    obtain ⟨u, hu⟩ := (ciInf_lt_iff (bddBelow_future_range f s t)).mp ha'
    exact (ciInf_le (bddBelow_runningInf_range (DLoc.shift s f) t) u).trans_lt
      (by change f.1 (s + u) - f.1 s < a; linarith)
  · apply le_ciInf
    intro u
    exact sub_le_sub_right (hA u) (f.1 s)

theorem runningInfLoc_add (f : DLoc) (s t : ℝ≥0) :
    runningInfLoc f (s + t) =
      min (runningInfLoc f s) (f.1 s + runningInfLoc (DLoc.shift s f) t) := by
  let A : ℝ := ⨅ u : Set.Iic t, f.1 (s + u)
  have hA (u : Set.Iic t) : A ≤ f.1 (s + u) :=
    ciInf_le (bddBelow_future_range f s t) u
  have hshift : f.1 s + runningInfLoc (DLoc.shift s f) t = A := by
    rw [runningInfLoc_shift]
    dsimp [A]
    ring
  rw [hshift]
  apply le_antisymm
  · apply le_min
    · exact runningInfLoc_antitone f (by simp)
    · apply le_ciInf
      intro u
      exact runningInfLoc_le_eval f (s + t) ⟨s + u, add_le_add le_rfl u.2⟩
  · apply le_ciInf
    intro v
    by_cases hvs : (v : ℝ≥0) ≤ s
    · exact (min_le_left _ _).trans (runningInfLoc_le_eval f s ⟨v, hvs⟩)
    · have hsv : s ≤ (v : ℝ≥0) := le_of_not_ge hvs
      let u : ℝ≥0 := (v : ℝ≥0) - s
      have hut : u ≤ t := by
        apply tsub_le_iff_right.mpr
        have hv : (v : ℝ≥0) ≤ s + t := v.2
        simpa only [add_comm t s] using hv
      have huv : s + u = (v : ℝ≥0) := add_tsub_cancel_of_le hsv
      rw [← huv]
      exact (min_le_right _ _).trans (hA ⟨u, hut⟩)

private theorem measurable_runningInf (t : ℝ≥0) :
    Measurable (fun f : DLoc => runningInfLoc f t) :=
  measurable_runningInfLoc_uncurry.comp (measurable_const.prodMk measurable_id)

theorem measurable_stable_inf_joint (hξ : IsStableProcess θ ρ C ξ μ) :
    Measurable (fun p : ℝ≥0 × Ω => runningInfLoc (stableCadlagPath hξ p.2) p.1) := by
  let f (p : ℝ≥0 × Ω) : ℝ≥0 × DLoc := (p.1, stableCadlagPath hξ p.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_stableCadlagPath hξ).comp measurable_snd)
  exact Measurable.comp (f := f) measurable_runningInfLoc_uncurry hf

theorem measurable_stable_shift (a : ℝ≥0) : Measurable (DLoc.shift a) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (DLoc.shift a)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact ((DLoc.measurable_eval (a + t)).sub (DLoc.measurable_eval a)).comap_le

/-- The stable past and centered future, with the latter as a càdlàg random path. -/
theorem indepFun_stable_past_shift (hξ : IsStableProcess θ ρ C ξ μ) (a : ℝ≥0) :
    IndepFun (fun ω (s : Iic a) => ξ ω s) (fun ω => DLoc.shift a (stableCadlagPath hξ ω)) μ := by
  let future (ω : Ω) (u : ℝ≥0) := ξ ω (a + u) - ξ ω a
  apply indep_of_indep_of_le (indepFun_process_shift hξ a) le_rfl
  change MeasurableSpace.comap (fun ω => DLoc.shift a (stableCadlagPath hξ ω))
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap future inferInstance
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  change MeasurableSpace.comap ((fun f : Path => f t) ∘ future) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

theorem indepFun_eval_shift_inf (hξ : IsStableProcess θ ρ C ξ μ) (a t : ℝ≥0) :
    IndepFun (fun ω => ξ ω a) (fun ω => runningInfLoc (DLoc.shift a (stableCadlagPath hξ ω)) t) μ :=
  (indepFun_stable_past_shift hξ a).comp
    (measurable_pi_apply (⟨a, le_rfl⟩ : Iic a)) (measurable_runningInf t)

private theorem measure_shift_inf_add_eq_zero (hξ : IsStableProcess θ ρ C ξ μ)
    (hθ : 0 < θ) (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    {a t : ℝ≥0} (ha : 0 < a) (c : ℝ) :
    μ {ω | ξ ω a + runningInfLoc (DLoc.shift a (stableCadlagPath hξ ω)) t = c} = 0 := by
  let X (ω : Ω) := ξ ω a
  let Y (ω : Ω) := runningInfLoc (DLoc.shift a (stableCadlagPath hξ ω)) t
  let E : Set (ℝ × ℝ) := {p | p.1 + p.2 = c}
  let := hξ.isProbabilityMeasure
  have hX : Measurable X := hξ.measurable a
  have hY : Measurable Y := (measurable_runningInf t).comp
    ((measurable_stable_shift a).comp (measurable_stableCadlagPath hξ))
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have hind := indepFun_eval_shift_inf hξ a t
  change μ ((fun ω => (X ω, Y ω)) ⁻¹' E) = 0
  rw [← Measure.map_apply (hX.prodMk hY) hE, hind.map_prod_eq_prod_map_map hX.aemeasurable
    hY.aemeasurable, Measure.prod_apply_symm hE]
  have hsec (y : ℝ) : (fun x => (x, y)) ⁻¹' E = {c - y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, E, Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  simp_rw [hsec]
  trans (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ.map Y)
  · apply lintegral_congr
    intro y
    exact stable_marginal_singleton hξ hθ hC hphase ha (c - y)
  · exact lintegral_zero

private lemma exists_rat_split_runningInf {f : DLoc} {t : ℝ≥0} {c : ℝ}
    (h0 : f.1 0 = 0) (hc : c < 0) (hIc : runningInfLoc f t = c) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < (t : ℝ) ∧
      f.1 (Real.toNNReal q) + runningInfLoc (DLoc.shift (Real.toNNReal q) f)
        (t - Real.toNNReal q) = c := by
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ≥0), c / 2 < f.1 u :=
    (f.2.isRightContinuous 0).eventually (isOpen_Ioi.mem_nhds (by
      show c / 2 < f.1 0
      rw [h0]
      linarith))
  obtain ⟨b, hb, hbmem⟩ := (nhdsGT_basis (0 : ℝ≥0)).mem_iff.mp hev
  have hclt : c < c / 2 := by linarith
  have hIlt : runningInfLoc f t < c / 2 := by rw [hIc]; exact hclt
  obtain ⟨u, hut, hu⟩ := exists_eval_lt_of_runningInfLoc_lt hIlt
  have hu0 : 0 < u := by
    apply pos_iff_ne_zero.mpr
    intro huzero
    subst u
    rw [h0] at hu
    linarith
  have hqt : 0 < min (b : ℝ) (u : ℝ) := lt_min hb hu0
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hqt
  have hq0R : (0 : ℝ) ≤ q := hq0.le
  have hqb : (q : ℝ) < (b : ℝ) := hq.trans_le (min_le_left _ _)
  have hqu : (q : ℝ) < (u : ℝ) := hq.trans_le (min_le_right _ _)
  let a : ℝ≥0 := Real.toNNReal q
  have hq0Q : (0 : ℚ) < q := by exact_mod_cast hq0
  have ha0 : 0 < a := Real.toNNReal_pos.mpr hq0
  have haR : (a : ℝ) = (q : ℝ) := Real.coe_toNNReal q hq0R
  have haut : a ≤ t := by
    rw [← NNReal.coe_le_coe, haR]
    exact (hqu.trans_le (by exact_mod_cast hut)).le
  have hsmall {v : ℝ≥0} (hvq : v ≤ a) : c / 2 < f.1 v := by
    have hva : (v : ℝ) ≤ (a : ℝ) := by exact_mod_cast hvq
    rw [haR] at hva
    have hvb : v < b := by
      rw [← NNReal.coe_lt_coe]
      exact hva.trans_lt hqb
    by_cases hvzero : v = 0
    · subst v
      rw [h0]
      linarith
    · have hvpos : 0 < v := pos_iff_ne_zero.mpr hvzero
      exact hbmem ⟨hvpos, hvb⟩
  have hcI : c < runningInfLoc f a := by
    have hfrac : c / 2 ≤ runningInfLoc f a := by
      apply le_runningInfLoc
      intro v
      exact (hsmall v.2).le
    exact hclt.trans_le hfrac
  have hdecomp := runningInfLoc_add f a (t - a)
  rw [add_tsub_cancel_of_le haut, hIc] at hdecomp
  refine ⟨q, hq0Q, ?_, ?_⟩
  · exact hqu.trans_le (by exact_mod_cast hut)
  · change f.1 a + runningInfLoc (DLoc.shift a f) (t - a) = c
    by_contra hne
    have hcright : c ≤ f.1 a + runningInfLoc (DLoc.shift a f) (t - a) := by
      exact hdecomp.le.trans (min_le_right _ _)
    have hright : c < f.1 a + runningInfLoc (DLoc.shift a f) (t - a) :=
      lt_of_le_of_ne hcright (Ne.symm hne)
    have : c < min (runningInfLoc f a)
        (f.1 a + runningInfLoc (DLoc.shift a f) (t - a)) := lt_min hcI hright
    linarith [hdecomp, lt_min hcI hright]

/-- The running infimum of a nondegenerate stable process has no atoms at strictly
negative levels, including for the spectrally negative parameters of prop:hyper. -/
theorem stable_runningInf_noAtoms_neg (hξ : IsStableProcess θ ρ C ξ μ)
    (hθ : 0 < θ) (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    (t : ℝ≥0) {c : ℝ} (hc : c < 0) :
    μ {ω | runningInfLoc (stableCadlagPath hξ ω) t = c} = 0 := by
  classical
  let E : ℚ → Set Ω := fun q =>
    if 0 < q ∧ (q : ℝ) < (t : ℝ) then
      {ω | ξ ω (Real.toNNReal q) +
        runningInfLoc (DLoc.shift (Real.toNNReal q) (stableCadlagPath hξ ω))
          (t - Real.toNNReal q) = c}
    else ∅
  have hE (q : ℚ) : μ (E q) = 0 := by
    by_cases hq : 0 < q ∧ (q : ℝ) < (t : ℝ)
    · have hqR : (0 : ℝ) < q := by exact_mod_cast hq.1
      dsimp only [E]
      rw [ite_eq_left hq]
      exact measure_shift_inf_add_eq_zero hξ hθ hC hphase (Real.toNNReal_pos.mpr hqR) c
    · simp [E, hq]
  apply measure_mono_null _ (measure_iUnion_null hE)
  intro ω hω
  obtain ⟨q, hq₀, hqt, hq⟩ := exists_rat_split_runningInf (hξ.zero ω) hc hω
  refine mem_iUnion.mpr ⟨q, ?_⟩
  dsimp only [E]
  rw [ite_eq_left ⟨hq₀, hqt⟩]
  exact hq

/-- At a positive starting size, strict pointwise survival on a closed time interval
is almost surely equivalent to a strictly positive path infimum. -/
theorem ae_stable_survives_iff (hξ : IsStableProcess θ ρ C ξ μ)
    (hθ : 0 < θ) (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, (∀ u ≤ t, 0 < x + ξ ω u) ↔
      0 < x + runningInfLoc (stableCadlagPath hξ ω) t := by
  have hn := stable_runningInf_noAtoms_neg hξ hθ hC hphase t (neg_neg_of_pos hx)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with ω hω
  constructor
  · intro hs
    have hl : -x ≤ runningInfLoc (stableCadlagPath hξ ω) t :=
      le_runningInfLoc _ _ fun u => by
        change -x ≤ ξ ω u
        linarith [hs u u.2]
    linarith [lt_of_le_of_ne hl (Ne.symm hω)]
  · intro hi u hu
    have hl := runningInfLoc_le_eval (stableCadlagPath hξ ω) t ⟨u, hu⟩
    change runningInfLoc (stableCadlagPath hξ ω) t ≤ ξ ω u at hl
    linarith

end GrowthFragmentationMartingales.P52
