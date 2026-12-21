/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.TimeLimit

/-! # Generation tails of the population in Theorem 3.7 (`T3`)

For nonnegative index, the weight of living cells of generation at least `n` is a nonnegative
submartingale for the enriched filtration. On a bounded window, its supremum over any countable
set of observation times tends to zero almost surely as `n → ∞`. This is the generation part of
the uniform tail control needed for path regularity of the population weight.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20

/-- The weight of living cells of generation at least `n`. -/
@[expose] noncomputable def tailMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : Ulam, if n ≤ u.length then N20.birthWeight q (cellAt α x y l u t) else 0

theorem tailMass_add_liveCutMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0)
    (n : ℕ) : tailMass α x q y l t n + liveCutMass α x q y l t n = popSum α x y l q t := by
  show _ = ∑' u : Ulam, N20.birthWeight q (cellAt α x y l u t)
  unfold tailMass liveCutMass
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun u => ?_
  by_cases hu : n ≤ u.length
  · simp [hu, not_lt.mpr hu]
  · simp [hu, lt_of_not_ge hu]

theorem tailMass_antitone (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    Antitone (tailMass α x q y l t) := by
  intro n n' hnn'
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases hu : n' ≤ u.length
  · simp [hu, hnn'.trans hu]
  · simp [hu]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_tailMass {α x q : ℝ} (t : ℝ≥0) (n : ℕ) :
    Measurable[enrichedFiltration α x ξ ζ t, inferInstance]
      (fun w => tailMass α x q (ξ w) (ζ w) t n) := by
  classical
  let f (z : ℝ × ℕ) := if n ≤ z.2 then N20.birthWeight q z.1 else 0
  have hf : Measurable f := ((N20.measurable_birthWeight q).comp measurable_fst).ite
    (measurableSet_le measurable_const measurable_snd) measurable_const
  have he (w : Ω) : tailMass α x q (ξ w) (ζ w) t n =
      ∫⁻ z, f z ∂enrichedPop α x (ξ w) (ζ w) t := by
    rw [enrichedPop, lintegral_sum_measure]
    apply tsum_congr
    intro u
    by_cases h : 0 < cellAt α x (ξ w) (ζ w) u t
    · rw [ite_eq_left h, lintegral_dirac' _ hf]
    · rw [ite_eq_right h, lintegral_zero_measure]
      simp [N20.birthWeight, h]
  simp_rw [he]
  rw [enrichedFiltration_eq_comap_past]
  have hp : Measurable[MeasurableSpace.comap (enrichedPast α x ξ ζ t) inferInstance, _]
      (enrichedPast α x ξ ζ t) := fun s hs => ⟨s, hs, rfl⟩
  exact (Measure.measurable_lintegral hf).comp ((measurable_pi_apply (⟨t, le_rfl⟩ : Iic t)).comp hp)

/-- The nonnegative submartingale maximal inequality on a finite set of ordered observation
times bounded by `L`, with the initial set measurable at the starting time. -/
theorem mul_measure_finset_le_of_submartingale {T : Type*} [LinearOrder T]
    (F : Filtration T mΩ) (X : T → Ω → ℝ≥0∞)
    (hm : ∀ t, Measurable[F t, inferInstance] (X t)) (L : T)
    (hstep : ∀ {t : T} (_htL : t ≤ L) {A : Set Ω}, MeasurableSet[F t] A →
      (∫⁻ w in A, X t w ∂μ) ≤ ∫⁻ w in A, X L w ∂μ)
    (b : ℝ≥0∞) (S : Finset T) (hSL : ∀ t ∈ S, t ≤ L) {s : T} (hs : ∀ t ∈ S, s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    b * μ (A ∩ ⋃ t ∈ S, {w | b ≤ X t w}) ≤ ∫⁻ w in A, X L w ∂μ := by
  classical
  induction S using Finset.induction_on_min generalizing s A with
  | empty => simp
  | insert t S ht ih =>
    let B : Set Ω := {w | b ≤ X t w}
    have hB : MeasurableSet[F t] B := measurableSet_le measurable_const (hm t)
    have hst : s ≤ t := hs t (Finset.mem_insert_self _ _)
    have htL : t ≤ L := hSL t (Finset.mem_insert_self _ _)
    have hAt : MeasurableSet[F t] A := F.mono hst A hA
    have hb : b * μ (A ∩ B) ≤ ∫⁻ w in A ∩ B, X L w ∂μ := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' (F.le t _ (hAt.inter hB)) fun w hw => hw.2).trans
        (hstep htL (hAt.inter hB))
    have he : A ∩ (⋃ u ∈ insert t S, {w | b ≤ X u w}) =
        (A ∩ B) ∪ ((A \ B) ∩ ⋃ u ∈ S, {w | b ≤ X u w}) := by
      rw [Finset.set_biUnion_insert]
      ext w
      simp only [B, mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    rw [he]
    calc
      _ ≤ b * (μ (A ∩ B) + μ ((A \ B) ∩ ⋃ u ∈ S, {w | b ≤ X u w})) :=
        by gcongr; exact measure_union_le _ _
      _ ≤ (∫⁻ w in A ∩ B, X L w ∂μ) + ∫⁻ w in A \ B, X L w ∂μ := by
        rw [mul_add]
        exact add_le_add hb (ih (fun u hu => hSL u (Finset.mem_insert_of_mem hu))
          (fun u hu => (ht u hu).le) (hAt.diff hB))
      _ = ∫⁻ w in A, X L w ∂μ := lintegral_inter_add_sdiff _ _ (F.le t _ hB)

/-- The submartingale maximal inequality along any sequence of times bounded by `L`. -/
theorem mul_measure_iUnion_le_of_submartingale (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ≥0∞)
    (hm : ∀ t, Measurable[F t, inferInstance] (X t)) (L : ℝ≥0)
    (hstep : ∀ {t : ℝ≥0} (_htL : t ≤ L) {A : Set Ω}, MeasurableSet[F t] A →
      (∫⁻ w in A, X t w ∂μ) ≤ ∫⁻ w in A, X L w ∂μ)
    (b : ℝ≥0∞) (r : ℕ → ℝ≥0) (hr : ∀ i, r i ≤ L) :
    b * μ (⋃ i, {w | b ≤ X (r i) w}) ≤ ∫⁻ w, X L w ∂μ := by
  classical
  rw [measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  let S := (Finset.range (n + 1)).image r
  have hSL : ∀ t ∈ S, t ≤ L := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hr i
  have he : accumulate (fun i => {w | b ≤ X (r i) w}) n = ⋃ t ∈ S, {w | b ≤ X t w} := by
    ext w
    simp only [accumulate, mem_iUnion, mem_ofPred_eq, S, Finset.mem_image, Finset.mem_range,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨i, hi, hw⟩
      exact ⟨r i, ⟨i, hi, rfl⟩, hw⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hw⟩
      exact ⟨i, hi, hw⟩
  rw [he]
  simpa only [univ_inter, Measure.restrict_univ] using
    mul_measure_finset_le_of_submartingale F X hm L hstep b S hSL (s := 0) (fun t _ => zero_le)
      (A := univ) MeasurableSet.univ

/-- For nonnegative index, along any sequence of times in a bounded window, the supremum of the
weight of living cells of generation at least `n` tends to zero almost surely. -/
theorem ae_tendsto_iSup_tailMass (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    (r : ℕ → ℝ≥0) (N : ℝ≥0) (hr : ∀ i, r i ≤ N) :
    ∀ᵐ w ∂μ, Tendsto (fun n => ⨆ i, tailMass α x m (ξ w) (ζ w) (r i) n) atTop (𝓝 0) := by
  have := (h.isDriver []).isProbabilityMeasure
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let F : Filtration ℝ≥0 mΩ :=
    ⟨enrichedFiltration α x ξ ζ, monotone_enrichedFiltration α x, enrichedFiltration_le h α x⟩
  let X (n : ℕ) (t : ℝ≥0) (w : Ω) := tailMass α x m (ξ w) (ζ w) t n
  let Lv (n : ℕ) (t : ℝ≥0) (w : Ω) := liveCutMass α x m (ξ w) (ζ w) t n
  have hXm (n : ℕ) (t : ℝ≥0) : Measurable[F t, inferInstance] (X n t) := measurable_tailMass t n
  have hXm' (n : ℕ) (t : ℝ≥0) : Measurable (X n t) := (hXm n t).mono (F.le t) le_rfl
  have hLm (n : ℕ) (t : ℝ≥0) : Measurable (Lv n t) :=
    (measurable_liveCutMass t n).mono (enrichedFiltration_le h α x t) le_rfl
  have hfinL' (n : ℕ) (t : ℝ≥0) : ∫⁻ w, Lv n t w ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_liveCutMass_le h hq ha.1 hx t n)
  have hfinL (n : ℕ) (t : ℝ≥0) (B : Set Ω) : ∫⁻ w in B, Lv n t w ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinL' n t) (setLIntegral_le_lintegral _ _)
  -- The population weight projects onto the terminal mass.
  have hpop (t : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[F t] B) :
      ∫⁻ w in B, popSum α x (ξ w) (ζ w) m t ∂μ = ∫⁻ w in B, genLimit α x (ξ w) (ζ w) m ∂μ := by
    rw [setLIntegral_genLimit_eq_bornArea_add_popSum h ha hm hx t hA hB]
    have hz : ∫⁻ w in B, bornArea α x m (ξ w) (ζ w) t ∂μ = 0 :=
      (lintegral_congr_ae (ae_restrict_of_ae
        (ae_bornArea_eq_zero_of_nonneg h ha hm hx hα hA t))).trans lintegral_zero
    rw [hz, zero_add]
  -- The weight of the first generations is a supermartingale.
  have hlive {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) {B : Set Ω} (hB : MeasurableSet[F s] B) :
      ∫⁻ w in B, Lv n t w ∂μ ≤ ∫⁻ w in B, Lv n s w ∂μ := by
    have h₁ := setLIntegral_unborn_eq_live h (α := α) hq ha.1 hx t n (F.mono hst B hB)
    have h₂ := setLIntegral_unborn_eq_live h (α := α) hq ha.1 hx s n hB
    change _ = ∫⁻ w in B, Lv n t w ∂μ at h₁
    change _ = ∫⁻ w in B, Lv n s w ∂μ at h₂
    rw [← h₁, ← h₂]
    refine lintegral_mono fun w => ENNReal.tsum_le_tsum fun u => ?_
    by_cases hu : (t : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) u
    · have hu' : (s : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) u :=
        (ENNReal.coe_le_coe.mpr hst).trans_lt hu
      simp [hu, hu']
    · simp [hu]
  have hsplit (n : ℕ) (t : ℝ≥0) (B : Set Ω) :
      ∫⁻ w in B, X n t w ∂μ + ∫⁻ w in B, Lv n t w ∂μ =
        ∫⁻ w in B, popSum α x (ξ w) (ζ w) m t ∂μ := by
    rw [← lintegral_add_left (hXm' n t)]
    exact lintegral_congr fun w => tailMass_add_liveCutMass α x m (ξ w) (ζ w) t n
  -- The generation tail is a submartingale.
  have hstep (n : ℕ) {t L : ℝ≥0} (htL : t ≤ L) {B : Set Ω} (hB : MeasurableSet[F t] B) :
      ∫⁻ w in B, X n t w ∂μ ≤ ∫⁻ w in B, X n L w ∂μ := by
    refine (ENNReal.add_le_add_iff_right (hfinL n t B)).mp ?_
    rw [hsplit, hpop t hB, ← hpop L (F.mono htL B hB), ← hsplit]
    exact add_le_add le_rfl (hlive htL n hB)
  -- The expected tail at the end of the window vanishes as the generation grows.
  have hdecay : Tendsto (fun n => ∫⁻ w, X n N w ∂μ) atTop (𝓝 0) := by
    have hmono : Monotone fun n => Lv n N := fun n n' hnn' w =>
      ENNReal.tsum_le_tsum fun u => by
        by_cases hu : u.length < n
        · simp [hu, hu.trans_le hnn']
        · simp [hu]
    have hsup (w : Ω) : ⨆ n, Lv n N w = popSum α x (ξ w) (ζ w) m N :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab => hmono hab w)
        (tendsto_liveCutMass α x m (ξ w) (ζ w) N)
    have hLlim : Tendsto (fun n => ∫⁻ w, Lv n N w ∂μ) atTop (𝓝 (ENNReal.ofReal (x ^ m))) := by
      have h₁ : ∫⁻ w, popSum α x (ξ w) (ζ w) m N ∂μ = ⨆ n, ∫⁻ w, Lv n N w ∂μ := by
        rw [← lintegral_iSup (fun n => hLm n N) hmono]
        exact lintegral_congr fun w => (hsup w).symm
      rw [← lintegral_popSum_lower_eq h ha hm hx hα N, h₁]
      exact tendsto_atTop_iSup fun n n' hnn' => lintegral_mono (hmono hnn')
    have he (n : ℕ) : ∫⁻ w, X n N w ∂μ = ENNReal.ofReal (x ^ m) - ∫⁻ w, Lv n N w ∂μ := by
      have h₁ := hsplit n N univ
      simp only [Measure.restrict_univ] at h₁
      rw [lintegral_popSum_lower_eq h ha hm hx hα N] at h₁
      exact ENNReal.eq_sub_of_add_eq (hfinL' n N) h₁
    simp_rw [he]
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal (x ^ m))) hLlim
      (Or.inl ENNReal.ofReal_ne_top)
  have hbound (n : ℕ) (b : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
      μ {w | b < ⨆ i, X n (r i) w} ≤ (∫⁻ w, X n N w ∂μ) / b := by
    have hU := mul_measure_iUnion_le_of_submartingale F (X n) (hXm n) N
      (fun {_} htL {_} hB => hstep n htL hB) b r hr
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbt)] at hU
    refine (measure_mono fun w hw => ?_).trans hU
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp (show b < ⨆ i, X n (r i) w from hw)
    exact mem_iUnion.mpr ⟨i, hi.le⟩
  have hanti (w : Ω) : Antitone fun n => ⨆ i, X n (r i) w := fun n n' hnn' =>
    iSup_mono fun i => tailMass_antitone α x m (ξ w) (ζ w) (r i) hnn'
  have hzero (j : ℕ) : μ {w | ((j : ℝ≥0∞) + 1)⁻¹ < ⨅ n, ⨆ i, X n (r i) w} = 0 := by
    let b : ℝ≥0∞ := ((j : ℝ≥0∞) + 1)⁻¹
    have hb0 : b ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
    have hbt : b ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
    have hlim : Tendsto (fun n => (∫⁻ w, X n N w ∂μ) / b) atTop (𝓝 0) := by
      simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hdecay (Or.inr hb0)
    refine le_antisymm (ge_of_tendsto' hlim fun n =>
      (measure_mono fun w hw => ?_).trans (hbound n b hb0 hbt)) bot_le
    exact (show b < ⨅ n, ⨆ i, X n (r i) w from hw).trans_le (iInf_le _ n)
  have hall : ∀ᵐ w ∂μ, ∀ j : ℕ, ⨅ n, ⨆ i, X n (r i) w ≤ ((j : ℝ≥0∞) + 1)⁻¹ := by
    refine ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    simpa only [not_le] using hzero j
  filter_upwards [hall] with w hw
  have hinf : ⨅ n, ⨆ i, X n (r i) w = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hne
    exact (not_le.mpr hj) ((hw j).trans (ENNReal.inv_le_inv.mpr le_self_add))
  have hlim := tendsto_atTop_iInf (hanti w)
  rwa [hinf] at hlim

end GrowthFragmentationMartingales.N26
