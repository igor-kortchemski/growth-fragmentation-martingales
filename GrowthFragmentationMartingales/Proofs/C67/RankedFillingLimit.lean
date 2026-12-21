/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.PerimeterFibre
public import GrowthFragmentationMartingales.Proofs.C67.FiniteFillingLaws
public import GrowthFragmentationMartingales.Proofs.L32.PastPopulation
public import GrowthFragmentationMartingales.Proofs.P41.BirthMass

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

private def toDLoc (f : CadlagPath ℝ) : DLoc := ⟨⇑f, f.isCadlag⟩

private theorem measurable_toDLoc : Measurable toDLoc := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap toDLoc (⨆ s : ℝ≥0,
    MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro s
  rw [MeasurableSpace.comap_comp]
  exact (CadlagPath.measurable_eval s).comap_le

/-- The area weight of a ranked birth strictly before a deterministic horizon. -/
noncomputable def rankedHorizonWeight (β : ℝ) (T : ℝ≥0) (f : CadlagPath ℝ) (i : ℕ) : ℝ :=
  if negJumpTime f i < (T : ℝ≥0∞) then negJumpSize f i ^ β else 0

theorem measurable_rankedHorizonWeight {β : ℝ} (hβ : 0 ≤ β) (T : ℝ≥0) (i : ℕ) :
    Measurable (fun f => rankedHorizonWeight β T f i) := by
  have hm := N6.measurable_rankedNegJump_dloc i
  have ht := hm.1.comp measurable_toDLoc
  have hz := hm.2.comp measurable_toDLoc
  change Measurable (fun f : CadlagPath ℝ => negJumpTime f i) at ht
  change Measurable (fun f : CadlagPath ℝ => negJumpSize f i) at hz
  have hw := (Real.continuous_rpow_const hβ).measurable.comp hz
  change Measurable (fun f : CadlagPath ℝ => negJumpSize f i ^ β) at hw
  exact hw.ite (measurableSet_lt ht measurable_const) measurable_const

/-- Positive ranked births before a fixed horizon have distinct actual
times and the ranking reports their correct drop sizes. -/
theorem rankedHorizonWeight_births (β : ℝ) (T : ℝ≥0) (f : CadlagPath ℝ)
    {k : ℕ} (J : Set (Fin k))
    (hJ : ∀ i ∈ J, 0 < negJumpSize f i.val ∧ negJumpTime f i.val < (T : ℝ≥0∞)) :
    let t (j : J) := (negJumpTime f j.val.val).toNNReal
    Function.Injective t ∧ ∀ j : J, t j < T ∧
      0 < negJump f (t j) ∧ rankedHorizonWeight β T f j.val.val = negJump f (t j) ^ β := by
  intro t
  have he (j : J) : ∃ s, IsRankedNegJump f j.val.val s := by
    by_contra hn
    have hz := N20.negJumpSize_eq_zero_of_unranked hn
    exact (hJ j.val j.property).1.ne' hz
  choose s hs using he
  have ht (j : J) : t j = s j := by
    change (negJumpTime f j.val.val).toNNReal = s j
    rw [N6.negJumpTime_of_rank (hs j), ENNReal.toNNReal_coe]
  refine ⟨?_, fun j => ?_⟩
  · intro j l hjl
    apply Subtype.ext
    apply Fin.ext
    apply N6.rank_eq_of_time_eq
    · rw [N6.negJumpTime_of_rank (hs j)]
      exact ENNReal.coe_ne_top
    · rw [N6.negJumpTime_of_rank (hs j), N6.negJumpTime_of_rank (hs l), ← ht, ← ht, hjl]
  · have hh := (hJ j.val j.property).2
    rw [N6.negJumpTime_of_rank (hs j), ENNReal.coe_lt_coe] at hh
    refine ⟨(ht j).symm ▸ hh, (ht j).symm ▸ (hs j).1, ?_⟩
    rw [rankedHorizonWeight, ite_eq_left (hJ j.val j.property).2,
      N6.negJumpSize_of_rank (hs j), ht]

/-- At each deterministic horizon the ranked finite sum of independent
limit fillings is stochastically dominated by the whole volume limit.
The two map models supply the ordered frontier and their additive lattice
correction to a live perimeter drop. -/
theorem ranked_volume_tail_le_of_frontier
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    {μ : ∀ n, Measure (Ωₙ n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Y : ∀ n, Ωₙ n → Path} {Z : Ω → Path} (h : TendstoInLaw atTop μ Y ν Z)
    (K : ℕ → Set (CadlagPath ℝ)) (hK : ∀ n, (K n).Countable)
    (hne : ∀ n, (K n).Nonempty)
    (hmem : ∀ n, ∀ᵐ v ∂μ n, CadlagPath.ofFun (Y n v) ∈ K n)
    (Good : ∀ n, Ωₙ n → Prop) (hGood : ∀ n, ∀ᵐ v ∂μ n, Good n v)
    (hrealize : ∀ n f, f ∈ K n → ∃ v, Good n v ∧ Y n v = ⇑f)
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (hpTop : Tendsto p atTop atTop)
    {β : ℝ} (hβ : 0 < β) (δ : ℝ) (T : ℝ≥0)
    (L : ∀ n, Ωₙ n → List ℕ)
    (hmatch : ∀ n v, Good n v → ∀ {I : Type} [Fintype I] (t : I → ℝ≥0),
      Function.Injective t → (∀ j, t j < T) →
      (∀ j, 1 / (p n : ℝ) < negJump (Y n v) (t j)) →
      ∃ e : I ↪ Fin (L n v).length, ∀ j,
        negJump (Y n v) (t j) = (((L n v)[e j] : ℝ) - δ) / p n)
    {P : ℕ → ProbabilityMeasure ℝ} {S : ProbabilityMeasure ℝ}
    (hP : Tendsto P atTop (𝓝 S)) (hPnon : ∀ d, ∀ᵐ v ∂(P d : Measure ℝ), 0 ≤ v)
    {V : ℕ → ProbabilityMeasure ℝ} (hV : Tendsto V atTop (𝓝 S))
    (hdom : ∀ n r, (∫⁻ v, (weightedVolumeLaw
      (fun j : Fin (L n v).length => (((L n v)[j] : ℝ) / p n) ^ β)
      (fun j => P (L n v)[j]) : Measure ℝ) (Ioi r) ∂μ n) ≤ (V n : Measure ℝ) (Ioi r))
    (k : ℕ) (r : ℝ) :
    (∫⁻ w, (weightedVolumeLaw
      (fun i : Fin k => rankedHorizonWeight β T (CadlagPath.ofFun (Z w)) i.val)
      (fun _ => S) : Measure ℝ) (Ioi r) ∂ν) ≤ (S : Measure ℝ) (Ioi r) := by
  classical
  obtain ⟨Y', Z', hY', hZ', hlaw, hZlaw, halign⟩ := exists_perimeter_coupling_align_live_drops h
  let a (f : CadlagPath ℝ) (i : Fin k) := rankedHorizonWeight β T f i.val
  let B (f : CadlagPath ℝ) := weightedVolumeLaw (a f) (fun _ => S)
  have hB (s : ℝ) : Measurable (fun f => (B f : Measure ℝ) (Ioi s)) :=
    measurable_weightedVolumeLaw_tail a (fun i => measurable_rankedHorizonWeight hβ.le T i.val) _ s
  have htr : (∫⁻ w, (B (Z' w) : Measure ℝ) (Ioi r) ∂volume) =
      ∫⁻ w, (B (CadlagPath.ofFun (Z w)) : Measure ℝ) (Ioi r) ∂ν := by
    have hm : AEMeasurable (CadlagPath.ofFun ∘ Z) ν := h.aePath_limit.aemeasurable_ofFun
    rw [← lintegral_map (hB r) hZ', hZlaw, lintegral_map' (hB r).aemeasurable hm]
    rfl
  change (∫⁻ w, (B (CadlagPath.ofFun (Z w)) : Measure ℝ) (Ioi r) ∂ν) ≤ _
  rw [← htr]
  refine integrated_volume_tail_le_of_countably_supported_paths (volume : Measure unitInterval)
    μ h.aePath hY' hlaw K hK hne hmem hV hdom
    (fun s => (hB s).comp hZ') ?_ r
  intro s
  have hmem' (n : ℕ) : ∀ᵐ w ∂(volume : Measure unitInterval), Y' n w ∈ K n := by
    apply (ae_map_iff (hY' n).aemeasurable (hK n).measurableSet).mp
    rw [hlaw]
    exact (ae_map_iff (h.aePath n).aemeasurable_ofFun (hK n).measurableSet).mpr (hmem n)
  filter_upwards [halign, ae_all_iff.mpr hmem'] with w hw hw'
  obtain ⟨clock, hc⟩ := hw
  let f := Z' w
  let J : Set (Fin k) := {i | 0 < negJumpSize f i.val ∧ negJumpTime f i.val < (T : ℝ≥0∞)}
  let t (j : J) := (negJumpTime f j.val.val).toNNReal
  obtain ⟨hti, ht⟩ := rankedHorizonWeight_births β T f J (fun _ hJ => hJ)
  have hz (i : Fin k) (hi : i ∉ J) : a f i = 0 := by
    by_cases hT : negJumpTime f i.val < (T : ℝ≥0∞)
    · rcases N20.negJumpSize_eq_zero_or_pos f i.val with he | he
      · simp [a, rankedHorizonWeight, hT, he, Real.zero_rpow hβ.ne']
      · exact (hi ⟨he, hT⟩).elim
    · simp [a, rankedHorizonWeight, hT]
  let X (n : ℕ) (j : J) := negJump (Y' n w) (clock n (t j))
  let d (n : ℕ) (j : J) := ⌊(p n : ℝ) * X n j + δ⌋₊
  let R (n : ℕ) := weightedVolumeLaw
    (fun j : J => ((d n j : ℝ) / p n) ^ β) (fun j => P (d n j))
  have hpR : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hpTop
  have hinv : Tendsto (fun n => 1 / (p n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    change Tendsto ((fun x : ℝ => x⁻¹) ∘ fun n => (p n : ℝ)) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp hpR
  have hevent : ∀ᶠ n in atTop, ∀ j : J, clock n (t j) < T ∧ 1 / (p n : ℝ) < X n j := by
    apply eventually_all.mpr
    intro j
    have hh := hc (t j) (ht j).2.1
    refine (hh.1.eventually (Iio_mem_nhds (ht j).1)).and ?_
    have hlim : Tendsto (fun n => X n j - 1 / (p n : ℝ)) atTop (𝓝 (negJump f (t j))) := by
      simpa only [sub_zero] using hh.2.sub hinv
    exact (hlim.eventually (Ioi_mem_nhds (ht j).2.1)).mono fun _ q => sub_pos.mp q
  have hd_eq (n : ℕ) (hn : ∀ j : J, clock n (t j) < T ∧ 1 / (p n : ℝ) < X n j)
      (v : Ωₙ n) (hv : Good n v) (heq : Y n v = ⇑(Y' n w)) :
      ∃ e : J ↪ Fin (L n v).length, ∀ j,
        (L n v)[e j] = d n j ∧ (d n j : ℝ) / p n = X n j + δ / p n := by
    obtain ⟨e, he⟩ := hmatch n v hv (fun j : J => clock n (t j))
      ((clock n).injective.comp hti) (fun j => (hn j).1)
      (fun j => by simpa only [heq] using (hn j).2)
    refine ⟨e, fun j => ?_⟩
    have hp₀ : (p n : ℝ) ≠ 0 := by exact_mod_cast (hp n).ne'
    have hX : X n j = (((L n v)[e j] : ℝ) - δ) / p n := by
      simpa only [heq] using he j
    have hh : (p n : ℝ) * X n j + δ = ((L n v)[e j] : ℝ) := by
      rw [hX, ← mul_div_assoc, mul_div_cancel_left₀ _ hp₀, sub_add_cancel]
    have hd : d n j = (L n v)[e j] := by
      dsimp only [d]
      rw [hh, Nat.floor_natCast]
    exact ⟨hd.symm, by rw [hd, hX, sub_div, sub_add_cancel]⟩
  have hscaled (j : J) : Tendsto (fun n => (d n j : ℝ) / p n) atTop (𝓝 (negJump f (t j))) := by
    have hinvδ : Tendsto (fun n => δ / (p n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using hinv.const_mul δ
    have hh : Tendsto (fun n => X n j + δ / (p n : ℝ)) atTop (𝓝 (negJump f (t j))) := by
      simpa only [add_zero] using (hc (t j) (ht j).2.1).2.add hinvδ
    apply hh.congr'
    filter_upwards [hevent] with n hn
    obtain ⟨v, hv, heq⟩ := hrealize n _ (hw' n)
    obtain ⟨e, hde⟩ := hd_eq n hn v hv heq
    exact (hde j).2.symm
  have hdTop (j : J) : Tendsto (fun n => d n j) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    have hh : Tendsto (fun n => (M : ℝ) / (p n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using hinv.const_mul (M : ℝ)
    have hhalf := half_pos (ht j).2.1
    filter_upwards [hh.eventually (Iio_mem_nhds hhalf),
      (hscaled j).eventually (Ioi_mem_nhds (half_lt_self (ht j).2.1))] with n h₁ h₂
    have hnon : 0 < (p n : ℝ) := by exact_mod_cast hp n
    exact le_of_lt (by exact_mod_cast (div_lt_div_iff_of_pos_right hnon).mp (h₁.trans h₂))
  refine ⟨R, ?_, hevent.mono fun n hn => ?_⟩
  · have hr := tendsto_weightedVolumeLaw
      (fun j => (hscaled j).rpow_const (Or.inr hβ.le))
      (fun j => hP.comp (hdTop j))
    have hQ : B (Z' w) = weightedVolumeLaw
        (fun j : J => negJump f (t j) ^ β) (fun _ => S) := by
      change weightedVolumeLaw (a f) (fun _ => S) = _
      rw [weightedVolumeLaw_eq_subtype_of_zero J (a f) _ hz]
      congr 1
      funext j
      exact (ht j).2.2
    rw [hQ]
    exact hr
  · filter_upwards [hGood n] with v hv heq
    obtain ⟨e, hde⟩ := hd_eq n hn v hv heq
    exact weightedVolumeLaw_tail_le_frontier (fun d => ((d : ℝ) / p n) ^ β) P hPnon
      (fun d => Real.rpow_nonneg (by positivity) _) (fun j => (L n v)[j]) (d n) e
      (fun j => (hde j).1) s

end GrowthFragmentationMartingales.C67
