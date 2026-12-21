/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Subcritical
public import GrowthFragmentationMartingales.Proofs.Area.PopulationBound
public import Mathlib.Topology.Order.Real

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N5 N6 N20

private noncomputable def rationalObservation (t : ℝ≥0) (r : ℚ) : ℝ≥0 := min (r : ℝ).toNNReal t

private noncomputable def observation (t : ℝ≥0) (i : ℕ) : ℝ≥0 :=
  rationalObservation t ((Encodable.decode i : Option ℚ).getD 0)

private theorem observation_encode (t : ℝ≥0) (r : ℚ) :
    observation t (Encodable.encode r) = rationalObservation t r := by
  simp [observation, Encodable.encodek]

private theorem cellProcess_near_zero_gt {α z K : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hk : 0 ≤ K) (h0 : K < cellProcess α z y l 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, K < cellProcess α z y l s := by
  have hz : 0 < z := by by_contra! h; simp [cellProcess, h.not_gt, not_lt.mpr hk] at h0
  have hL : (0 : ℝ≥0∞) < lampertiTotal α y l := by
    simpa using (cellProcess_pos_iff hy hz 0).mp (hk.trans_lt h0)
  have he : ∃ η : ℝ≥0, 0 < η ∧ ((clockScale α z * η : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l := by
    obtain ⟨a, ha, ha'⟩ := exists_between hL
    have haf := ne_top_of_lt ha'
    refine ⟨a.toNNReal / clockScale α z,
      div_pos (ENNReal.toNNReal_pos ha.ne' haf) (clockScale_pos hz), ?_⟩
    rw [mul_div_cancel₀ _ (clockScale_pos hz).ne', ENNReal.coe_toNNReal haf]
    exact ha'
  obtain ⟨η, hη, hη'⟩ := he
  have hc := (isCadlag_cellProcess_stop hy hz ((cellProcess_pos_iff hy hz η).mpr hη')).isRightContinuous 0
  have hg : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), K < cellProcess α z y l (min s η) :=
    hc.eventually (eventually_gt_nhds (by simpa using h0))
  obtain ⟨d, hd, hδ⟩ := (nhdsGT_basis (0 : ℝ≥0)).eventually_iff.mp hg
  refine ⟨min d η, lt_min hd hη, fun s hs => ?_⟩
  have heq : min s η = s := min_eq_left (hs.2.trans_le (min_le_right _ _)).le
  simpa only [heq] using hδ ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩

/-- A positive birth size above a threshold is witnessed by a rational observation after the
 birth, or by the endpoint itself if the birth is at the endpoint. -/
private theorem exists_observation_cellAt_gt {α x K : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hK : 0 ≤ K) {u : Ulam} {t : ℝ≥0}
    (hb : birthTime α x y l u ≤ t) (h0 : K < cell α x y l u 0) :
    ∃ i : ℕ, K < cellAt α x y l u (observation t i) := by
  let B := birthTime α x y l u
  have hB : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  let b := B.toNNReal
  have hb' : (b : ℝ≥0∞) = B := ENNReal.coe_toNNReal hB
  have hbt : b ≤ t := ENNReal.coe_le_coe.mp (hb' ▸ hb)
  rcases hbt.eq_or_lt with hEq | hLt
  · obtain ⟨r, hr⟩ := exists_rat_gt (t : ℝ)
    have he : observation t (Encodable.encode r) = t := by
      rw [observation_encode, rationalObservation, min_eq_right]
      exact (Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr.le)).mpr hr.le
    refine ⟨Encodable.encode r, ?_⟩
    rw [he, cellAt, ite_eq_left hb, ← show b = t from hEq, tsub_self]
    exact h0
  · let z := initialSize α x y l u
    have hcell : cell α x y l u = cellProcess α z (y u) (l u) := by cases u <;> rfl
    obtain ⟨δ, hδ, hδ'⟩ := cellProcess_near_zero_gt (hy u) hK (hcell ▸ h0)
    have hinterval : b < min t (b + δ) := lt_min hLt (lt_add_of_pos_right _ hδ)
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hinterval)
    have hrpos : 0 ≤ (r : ℝ) := b.coe_nonneg.trans hr₁.le
    have hrb : b < (r : ℝ).toNNReal := NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal _ hrpos] using hr₁)
    have hrt : (r : ℝ).toNNReal < min t (b + δ) := NNReal.coe_lt_coe.mp
      (by simpa [Real.coe_toNNReal _ hrpos] using hr₂)
    have he : observation t (Encodable.encode r) = (r : ℝ).toNNReal := by
      rw [observation_encode, rationalObservation, min_eq_left (hrt.trans_le (min_le_left _ _)).le]
    refine ⟨Encodable.encode r, ?_⟩
    have hb'' : birthTime α x y l u ≤ ((r : ℝ).toNNReal : ℝ≥0∞) := by
      change B ≤ _
      rw [← hb']
      exact ENNReal.coe_le_coe.mpr hrb.le
    rw [he, cellAt, ite_eq_left hb'', hcell]
    change K < cellProcess α z (y u) (l u) ((r : ℝ).toNNReal - b)
    exact hδ' _ ⟨tsub_pos_of_lt hrb, (tsub_lt_iff_right hrb.le).mpr
      (by simpa [add_comm δ b] using hrt.trans_le (min_le_right _ _))⟩

private def boundedPast (α x p : ℝ) {Ω : Type*} (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) (k : ℕ) : Set Ω :=
  {w | ∀ i, popSum α x (ξ w) (ζ w) p (observation t i) < (2 : ℝ≥0∞) ^ k}

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

omit mΩ in
private theorem measurableSet_boundedPast (α x p : ℝ) (t : ℝ≥0) (k : ℕ) :
    MeasurableSet[enrichedFiltration α x ξ ζ t] (boundedPast α x p ξ ζ t k) := by
  let f (i : ℕ) (w : Ω) := popSum α x (ξ w) (ζ w) p (observation t i)
  have he : boundedPast α x p ξ ζ t k = ⋂ i, {w | f i w < (2 : ℝ≥0∞) ^ k} := by
    ext w
    simp [boundedPast, f]
  rw [he]
  refine MeasurableSet.iInter fun i => measurableSet_lt ?_ measurable_const
  exact (measurable_popSum_popFiltration α x p (ξ := ξ) (ζ := ζ) _).mono
    (popFiltration_le_enrichedAt (show observation t i ≤ t from min_le_right _ _)) le_rfl

private theorem cell_birth_le_of_mem_boundedPast (h : IsCellDriving c ξ ζ μ) {α x p : ℝ}
    (hp : 0 < p) {t : ℝ≥0} {k : ℕ} {w : Ω} (hw : w ∈ boundedPast α x p ξ ζ t k)
    {u : Ulam} (hu : birthTime α x (ξ w) (ζ w) u ≤ t) :
    cell α x (ξ w) (ζ w) u 0 ≤ ((2 : ℝ) ^ k) ^ p⁻¹ := by
  let K := ((2 : ℝ) ^ k) ^ p⁻¹
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  by_contra! hlt
  obtain ⟨i, hi⟩ := exists_observation_cellAt_gt (fun u => (h.isDriver u).cadlag w) hK hu hlt
  let z := cellAt α x (ξ w) (ζ w) u (observation t i)
  have hz : 0 < z := hK.trans_lt hi
  have he : ((2 : ℝ) ^ k) < z ^ p := (Real.rpow_inv_lt_iff_of_pos (by positivity) hz.le hp).mp hi
  have hle : ENNReal.ofReal (z ^ p) ≤ popSum α x (ξ w) (ζ w) p (observation t i) := by
    unfold popSum
    simpa only [show 0 < cellAt α x (ξ w) (ζ w) u (observation t i) from hz, ite_true] using
      (ENNReal.le_tsum (f := fun v => if 0 < cellAt α x (ξ w) (ζ w) v (observation t i) then
        ENNReal.ofReal (cellAt α x (ξ w) (ζ w) v (observation t i) ^ p) else 0) u)
  have hh : (2 : ℝ≥0∞) ^ k < ENNReal.ofReal (z ^ p) := by
    have h₁ : ENNReal.ofReal ((2 : ℝ) ^ k) = (2 : ℝ≥0∞) ^ k := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h₁]
    exact ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hz _)|>.mpr he
  exact (hh.trans_le hle).not_ge (le_of_lt (hw i))

private theorem bornBirthMass_le_mul_of_boundedPast (h : IsCellDriving c ξ ζ μ) {α x p q : ℝ}
    (hp : 0 < p) (hqp : q < p) {t : ℝ≥0} {k : ℕ} {w : Ω} (hw : w ∈ boundedPast α x p ξ ζ t k)
    (n : ℕ) : bornBirthMass α x p (ξ w) (ζ w) t n ≤
      ENNReal.ofReal ((((2 : ℝ) ^ k) ^ p⁻¹) ^ (p - q)) * genSum α x (ξ w) (ζ w) q n := by
  classical
  unfold bornBirthMass genSum
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  let z := cell α x (ξ w) (ζ w) u 0
  by_cases hu : birthTime α x (ξ w) (ζ w) u ≤ t
  · by_cases hz : 0 < z
    · change (if birthTime α x (ξ w) (ζ w) u ≤ t then birthWeight p z else 0) ≤ _
      simp only [hu, ite_true, birthWeight, show 0 < cell α x (ξ w) (ζ w) u 0 from hz, hz]
      have hr : z ^ p = z ^ (p - q) * z ^ q := by
        rw [← Real.rpow_add hz, sub_add_cancel]
      rw [hr, ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]
      gcongr
      exact cell_birth_le_of_mem_boundedPast h hp hw hu
    · simpa only [hu, ite_true, birthWeight, show ¬0 < cell α x (ξ w) (ζ w) u 0 from hz,
        ite_false, mul_zero] using (le_refl (0 : ℝ≥0∞))
  · simp [hu]

/-- Summability on a measurable event passes to conditional expectations on that event and
 forces their terms to converge to zero almost surely. -/
private theorem ae_tendsto_condExp_toReal_of_summable_restrict {m : MeasurableSpace Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[m] A)
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ n, Measurable[mΩ, _] (f n))
    (hfin : ∀ n, (∫⁻ w, f n w ∂μ) ≠ ⊤)
    (hs : (∑' n, ∫⁻ w in A, f n w ∂μ) ≠ ⊤) :
    ∀ᵐ w ∂μ.restrict A, Tendsto (fun n => μ[fun v => (f n v).toReal | m] w) atTop (𝓝 0) := by
  let E (n : ℕ) := μ[fun v => (f n v).toReal | m]
  let G (n : ℕ) (w : Ω) := ENNReal.ofReal (E n w)
  have hpos (n : ℕ) : 0 ≤ᵐ[μ.restrict A] E n := ae_restrict_of_ae
    (condExp_nonneg (m := m) (ae_of_all _ fun _ => ENNReal.toReal_nonneg))
  have hG (n : ℕ) : Measurable[mΩ, _] (G n) :=
    (stronglyMeasurable_condExp.measurable.mono hm le_rfl).ennreal_ofReal
  have he (n : ℕ) : (∫⁻ w in A, G n w ∂μ) = ∫⁻ w in A, f n w ∂μ := by
    have hint : Integrable (fun w => (f n w).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top (hf n).aemeasurable (hfin n)
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.restrict (hpos n),
      show (∫ w in A, E n w ∂μ) = ∫ w in A, (f n w).toReal ∂μ from setIntegral_condExp hm hint hA,
      integral_toReal (hf n).aemeasurable (ae_restrict_of_ae (ae_lt_top (hf n) (hfin n))),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hfin n) (setLIntegral_le_lintegral _ _))]
  have hsum : (∫⁻ w in A, ∑' n, G n w ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hG n).aemeasurable)]
    simpa only [he] using hs
  have hsum_meas : Measurable[mΩ, _] (fun w => ∑' n, G n w) := by
    let _ := mΩ
    exact Measurable.tsum hG
  filter_upwards [ae_lt_top (μ := μ.restrict A) hsum_meas hsum, ae_all_iff.mpr hpos] with w hw hp
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw.ne)
  have he' (n : ℕ) : (G n w).toReal = E n w := ENNReal.toReal_ofReal (hp n)
  exact (by simpa only [Function.comp_def, ENNReal.toReal_zero] using ht :
    Tendsto (fun n => (G n w).toReal) atTop (𝓝 0)).congr he'

/-- The conditional weight of cells already born in a remote generation vanishes almost surely
at the upper root. Localization only uses countably many observations of the population. -/
theorem ae_condExp_bornBirthMass_tendsto_zero (h : IsCellDriving c ξ ζ μ) {α x p : ℝ}
    (ha : c.IsAdmissible p) (hx : 0 < x) (t : ℝ≥0) :
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => μ[fun v => (bornBirthMass α x p (ξ v) (ζ v) t (n + 1)).toReal |
      enrichedFiltration α x ξ ζ t] w) atTop (𝓝 0) := by
  have := (h.isDriver []).isProbabilityMeasure
  have hp : c.IsRoot p := ⟨ha.2.1.le, ha.2.2.2.1⟩
  obtain ⟨q, hq, hκ⟩ := exists_subcritical_power ha.2 ha.2.1
  have hq₀ : 0 < q := le_max_left 0 0 |>.trans_lt hq.1
  let f (n : ℕ) (w : Ω) := bornBirthMass α x p (ξ w) (ζ w) t (n + 1)
  have hf (n : ℕ) : Measurable (f n) := measurable_bornBirthMass h α x p t (n + 1)
  have hfin (n : ℕ) : (∫⁻ w, f n w ∂μ) ≠ ⊤ := by
    have hh : (∫⁻ w, f n w ∂μ) ≤ ∫⁻ w, genSum α x (ξ w) (ζ w) p (n + 1) ∂μ := by
      apply lintegral_mono
      intro w
      dsimp only [f, bornBirthMass, genSum]
      apply ENNReal.tsum_le_tsum
      intro u
      change (if birthTime α x (ξ w) (ζ w) u ≤ t then birthWeight p (cell α x (ξ w) (ζ w) u 0) else 0)
        ≤ birthWeight p (cell α x (ξ w) (ζ w) u 0)
      split_ifs <;> simp
    rw [N19.lintegral_genSum h hp ha.1 hx α (n + 1)] at hh
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  let ρ := ∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ∂μ
  have hρ : ρ < 1 := lintegral_driverJumpPowerSum_lt_one h hq₀.le hκ ha.1
  have hsum (k : ℕ) : (∑' n, ∫⁻ w in boundedPast α x p ξ ζ t k, f n w ∂μ) ≠ ⊤ := by
    let C := ENNReal.ofReal ((((2 : ℝ) ^ k) ^ p⁻¹) ^ (p - q))
    have hb (n : ℕ) : (∫⁻ w in boundedPast α x p ξ ζ t k, f n w ∂μ) ≤
        (C * birthWeight q x) * ρ ^ (n + 1) := by
      calc
        _ ≤ ∫⁻ w in boundedPast α x p ξ ζ t k, C * genSum α x (ξ w) (ζ w) q (n + 1) ∂μ := by
          apply setLIntegral_mono' (enrichedFiltration_le h α x t _ (measurableSet_boundedPast α x p t k))
          exact fun w hw => bornBirthMass_le_mul_of_boundedPast h ha.2.1 hq.2 hw _
        _ ≤ ∫⁻ w, C * genSum α x (ξ w) (ζ w) q (n + 1) ∂μ := setLIntegral_le_lintegral _ _
        _ = _ := by
          rw [lintegral_const_mul _ (measurable_genSum h α x q (n + 1))]
          have he : (∫⁻ w, genSum α x (ξ w) (ζ w) q (n + 1) ∂μ) =
              birthWeight q x * ρ ^ (n + 1) := by
            rw [lintegral_congr_ae ((ae_generationBirthMass_eq_genSum h α q).mono fun w hw =>
              (hw x (n + 1)).symm)]
            exact lintegral_generationBirthMass_power h hp ha.1 α q hx.le (n + 1)
          rw [he, mul_assoc]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp [birthWeight, hx]))
      (ENNReal.mul_ne_top (hρ.trans ENNReal.one_lt_top).ne
        (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'))
  have he (k : ℕ) := ae_imp_of_ae_restrict (ae_tendsto_condExp_toReal_of_summable_restrict
    (enrichedFiltration_le h α x t) (measurableSet_boundedPast α x p t k) f hf hfin (hsum k))
  filter_upwards [ae_all_iff.mpr he,
    ae_popSum_bounded_observations h (α := α) ha hp hx (observation t)] with w hw ⟨k, hk⟩
  exact hw k hk

end GrowthFragmentationMartingales.N26
