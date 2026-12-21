/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Process.Basic
public import GrowthFragmentationMartingales.Proofs.Jumps.Compensation
public import Mathlib.Probability.Independence.Integration

/-!
# Independence of the future and the past of the driving process

The proof follows the finite-coordinate decomposition of the Lévy path law in the
self-similar Markov chain library.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpMeasure jumpTimes signedJump
  measurable_jumpMeasure lintegral_jumpMeasure)

namespace GrowthFragmentationMartingales.N4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path}
  {ζ : Ω → ℝ≥0∞} {c : Characteristics}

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
    (hξ : IsDriver c ξ ζ μ) (T : ℝ≥0)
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
    (hξ : IsDriver c ξ ζ μ) (T : ℝ≥0) :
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

/-- Shifting and centering the process preserves the driver hypotheses. -/
theorem isDriver_shift (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    IsDriver c (fun ω s => ξ ω (a + s) - ξ ω a) ζ μ := by
  refine ⟨hξ.isProbabilityMeasure, fun s => (hξ.measurable _).sub (hξ.measurable _),
    hξ.measurable_lifetime, fun ω => (DLoc.shift a ⟨ξ ω, hξ.cadlag ω⟩).2,
    fun ω => by simp, ?_, ?_, ?_, hξ.lifetime_gt⟩
  · intro n u hu
    apply (hξ.indep n (fun i => a + u i) (fun _ _ hij => add_le_add_right (hu hij) a)).congr
    intro i
    exact ae_of_all _ fun ω => by dsimp; ring
  · intro s t hst q hq hfin
    have he (ω : Ω) : ξ ω (a + t) - ξ ω a - (ξ ω (a + s) - ξ ω a) =
        ξ ω (a + t) - ξ ω (a + s) := by ring
    simp_rw [he]
    rw [hξ.laplace _ _ (add_le_add_right hst a) q hq hfin]
    push_cast
    ring_nf
  · have hshift : Measurable (fun (f : Path) (s : ℝ≥0) => f (a + s) - f a) :=
      measurable_pi_iff.mpr fun s => (measurable_pi_apply (a + s)).sub (measurable_pi_apply a)
    exact hξ.indepFun_lifetime.comp measurable_id hshift

/-- The driver as a random element of the space of càdlàg paths. -/
@[expose] def driverPath (hξ : IsDriver c ξ ζ μ) (ω : Ω) : DLoc := ⟨ξ ω, hξ.cadlag ω⟩

theorem measurable_driverPath (hξ : IsDriver c ξ ζ μ) : Measurable (driverPath hξ) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (driverPath hξ) (⨆ t : ℝ≥0,
    MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (hξ.measurable t).comap_le

private theorem indep_rawPast_shift (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    Indep ((DLoc.rawFiltration a).comap (driverPath hξ))
      (MeasurableSpace.comap (fun ω => DLoc.shift a (driverPath hξ ω)) inferInstance) μ := by
  let past (ω : Ω) (s : Iic a) := ξ ω s
  let future (ω : Ω) (u : ℝ≥0) := ξ ω (a + u) - ξ ω a
  apply indep_of_indep_of_le (indepFun_process_shift hξ a)
  · change MeasurableSpace.comap (driverPath hξ)
      (⨆ s ≤ a, MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤
      MeasurableSpace.comap past inferInstance
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
    intro s hs
    let r : Iic a := ⟨s, hs⟩
    change MeasurableSpace.comap ((fun x : Iic a → ℝ => x r) ∘ past) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le
  · change MeasurableSpace.comap (fun ω => DLoc.shift a (driverPath hξ ω))
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap future inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun x : Path => x t) ∘ future) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

private def timeMark (p : ℝ≥0 × ℝ × ℝ) : ℝ≥0 × ℝ := (p.1, p.2.2)

private theorem measurable_timeMark : Measurable timeMark :=
  measurable_fst.prodMk measurable_snd.snd

/-- The counting measure on the jump time and signed size. -/
noncomputable def jumpMarkMeasure (f : DLoc) : Measure (ℝ≥0 × ℝ) :=
  (jumpMeasure f).map timeMark

theorem measurable_jumpMarkMeasure : Measurable jumpMarkMeasure :=
  (Measure.measurable_map timeMark measurable_timeMark).comp measurable_jumpMeasure

theorem jumpMarkMeasure_apply (f : DLoc) {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) :
    jumpMarkMeasure f A =
      ∑' s : jumpTimes f.1, A.indicator 1 (s.1, signedJump f.1 s.1) := by
  rw [jumpMarkMeasure, Measure.map_apply measurable_timeMark hA, jumpMeasure,
    Measure.sum_apply _ (measurable_timeMark hA)]
  apply tsum_congr
  intro s
  rw [Measure.dirac_apply' _ (measurable_timeMark hA)]
  rfl

private theorem jumpMarkMeasure_eq_encard (f : DLoc) {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) :
    jumpMarkMeasure f A =
      ({s | s ∈ jumpTimes f.1 ∧ (s, signedJump f.1 s) ∈ A}.encard : ℝ≥0∞) := by
  let S : Set (jumpTimes f.1) := {s | (s.1, signedJump f.1 s.1) ∈ A}
  let e : S ≃ {s | s ∈ jumpTimes f.1 ∧ (s, signedJump f.1 s) ∈ A} :=
    { toFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [jumpMarkMeasure_apply f hA, ← encard_congr e, ← ENNReal.tsum_set_one]
  rw [show (∑' _ : S, (1 : ℝ≥0∞)) = ∑' s : jumpTimes f.1, S.indicator 1 s from
    tsum_subtype S (1 : jumpTimes f.1 → ℝ≥0∞)]
  apply tsum_congr
  intro s
  rfl

/-- At positive times, translating the origin preserves the signed mark. -/
theorem signedJump_shift (f : DLoc) (a : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    signedJump (DLoc.shift a f).1 s = signedJump f.1 (a + s) := by
  have h (u : ℝ≥0) : f.1 (a + u) = f.1 a + (DLoc.shift a f).1 u := by
    change _ = _ + (f.1 (a + u) - f.1 a)
    ring
  have hl := BGW.StableTrees.leftLim_add_time_of_eq f.2 (DLoc.shift a f).2 hs h
  unfold signedJump
  rw [h s, hl]
  ring

/-- Window counts are preserved by translating the time origin. -/
theorem jumpMarkMeasure_window_shift (f : DLoc) (a b : ℝ≥0)
    {C : Set ℝ} (hC : MeasurableSet C) :
    jumpMarkMeasure f (Ioc a b ×ˢ C) =
      jumpMarkMeasure (DLoc.shift a f) (Ioc 0 (b - a) ×ˢ C) := by
  rw [jumpMarkMeasure_eq_encard f (measurableSet_Ioc.prod hC),
    jumpMarkMeasure_eq_encard _ (measurableSet_Ioc.prod hC)]
  let S : Set ℝ≥0 := {s | s ∈ jumpTimes f.1 ∧ (s, signedJump f.1 s) ∈ Ioc a b ×ˢ C}
  let R : Set ℝ≥0 := {s | s ∈ jumpTimes (DLoc.shift a f).1 ∧
    (s, signedJump (DLoc.shift a f).1 s) ∈ Ioc 0 (b - a) ×ˢ C}
  change (S.encard : ℝ≥0∞) = R.encard
  have himage : (a + ·) '' R = S := by
    ext s
    constructor
    · rintro ⟨r, ⟨hr, ⟨hr₀, hrb⟩, hrC⟩, rfl⟩
      have ha : a < a + r := lt_add_of_pos_right a hr₀
      have hab : a ≤ b := by
        by_contra! hh
        rw [tsub_eq_zero_of_le hh.le] at hrb
        exact (not_lt_of_ge hrb) hr₀
      have hj := signedJump_shift f a hr₀
      have hb : a + r ≤ b := by
        simpa only [add_tsub_cancel_of_le hab] using add_le_add_right hrb a
      exact ⟨⟨zero_le.trans_lt ha, hj ▸ hr.2⟩, ⟨ha, hb⟩, hj ▸ hrC⟩
    · rintro ⟨hs, ⟨hsa, hsb⟩, hsC⟩
      have hr₀ : 0 < s - a := tsub_pos_of_lt hsa
      have ht : a + (s - a) = s := add_tsub_cancel_of_le hsa.le
      have hj := signedJump_shift f a hr₀
      rw [ht] at hj
      exact ⟨s - a, ⟨⟨hr₀, hj.symm ▸ hs.2⟩, ⟨hr₀, tsub_le_tsub_right hsb a⟩,
        hj.symm ▸ hsC⟩, ht⟩
  rw [← himage, (add_right_injective a).encard_image]

/-- The expected number of jumps in an initial window with a measurable set of signed marks. -/
theorem mean_jumpMarkMeasure_initial (hξ : IsDriver c ξ ζ μ) (T : ℝ≥0)
    {C : Set ℝ} (hC : MeasurableSet C) :
    (∫⁻ ω, jumpMarkMeasure (driverPath hξ ω) (Ioc 0 T ×ˢ C) ∂μ) =
      (T : ℝ≥0∞) * c.levy C := by
  have hm : MeasurableSet (Ioc 0 T ×ˢ C) := measurableSet_Ioc.prod hC
  let H (p : ℝ≥0 × ℝ × ℝ) := (Ioc 0 T ×ˢ C).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (timeMark p)
  have he := compensation hξ (H := H) ((measurable_const.indicator hm).comp measurable_timeMark)
  let := hξ.isProbabilityMeasure
  have hleft (ω : Ω) :
      jumpMarkMeasure (driverPath hξ ω) (Ioc 0 T ×ˢ C) =
        ∑' s : jumpTimes (ξ ω), H (s.1, Function.leftLim (ξ ω) s.1, signedJump (ξ ω) s.1) :=
    jumpMarkMeasure_apply _ hm
  simp_rw [hleft]
  rw [he]
  have hright (s : ℝ≥0) (ω : Ω) :
      (∫⁻ y, H (s, ξ ω s, y) ∂c.levy) =
        (Ioc 0 T).indicator (fun _ => c.levy C) s := by
    by_cases hs : s ∈ Ioc 0 T
    · rw [indicator_of_mem hs, ← lintegral_indicator_one hC]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ C <;> simp [H, timeMark, hs, hy]
    · rw [indicator_of_notMem hs]
      simp [H, timeMark, hs]
  simp_rw [hright, lintegral_const, measure_univ, mul_one]
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, lintegral_const, Measure.restrict_apply_univ, lebNN_Ioc,
    tsub_zero, mul_comm]

/-- Jump counts on a deterministic window factor against events in its raw past. -/
theorem mean_jumpMarkMeasure_past (hξ : IsDriver c ξ ζ μ) (a b : ℝ≥0)
    {A : Set DLoc} (hA : MeasurableSet[DLoc.rawFiltration a] A) {C : Set ℝ} (hC : MeasurableSet C) :
    (∫⁻ ω, A.indicator 1 (driverPath hξ ω) *
      jumpMarkMeasure (driverPath hξ ω) (Ioc a b ×ˢ C) ∂μ) =
      μ (driverPath hξ ⁻¹' A) * (((b - a : ℝ≥0) : ℝ≥0∞) * c.levy C) := by
  let g (f : DLoc) := jumpMarkMeasure f (Ioc 0 (b - a) ×ˢ C)
  have hg : Measurable g :=
    (Measure.measurable_coe (measurableSet_Ioc.prod hC)).comp measurable_jumpMarkMeasure
  have hAm : MeasurableSet (driverPath hξ ⁻¹' A) :=
    measurable_driverPath hξ (DLoc.rawFiltration.le a _ hA)
  have hs : Measurable (fun ω => DLoc.shift a (driverPath hξ ω)) :=
    (DLoc.measurable_shift_fixed a).comp (measurable_driverPath hξ)
  have hAp : MeasurableSet[(DLoc.rawFiltration a).comap (driverPath hξ)]
      (driverPath hξ ⁻¹' A) := ⟨A, hA, rfl⟩
  have hind := ((indep_rawPast_shift hξ a).indicator_indepFun (1 : ℝ≥0∞) hAp).comp measurable_id hg
  simp_rw [jumpMarkMeasure_window_shift _ a b hC]
  change (∫⁻ ω, (driverPath hξ ⁻¹' A).indicator 1 ω *
    (g ∘ fun ω => DLoc.shift a (driverPath hξ ω)) ω ∂μ) = _
  have hfact := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (measurable_const.indicator hAm) (hg.comp hs) hind
  rw [show (∫⁻ ω, (driverPath hξ ⁻¹' A).indicator 1 ω *
      (g ∘ fun ω => DLoc.shift a (driverPath hξ ω)) ω ∂μ) =
      (∫⁻ ω, (driverPath hξ ⁻¹' A).indicator 1 ω ∂μ) *
      ∫⁻ ω, g (DLoc.shift a (driverPath hξ ω)) ∂μ from hfact,
    lintegral_indicator_one hAm]
  congr 1
  exact mean_jumpMarkMeasure_initial (isDriver_shift hξ a) (b - a) hC

end GrowthFragmentationMartingales.N4
