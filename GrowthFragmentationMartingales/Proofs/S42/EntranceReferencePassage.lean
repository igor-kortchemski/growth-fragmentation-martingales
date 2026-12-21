/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SpectralEquilibrium
public import GrowthFragmentationMartingales.Proofs.S42.EntranceSummability

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N28

open N17 N5

private theorem pastClockCut_below_center {β u : ℝ} {Ω : Type*} {y : Ω → Path}
    (p : ℕ → Ω × ℝ) (Y : Ω → DLoc) (hY : ∀ w, (Y w).1 = y w)
    (hyz : ∀ w, y w 0 = 0)
    (hHeight : ∀ n, 0 < cycleHeight y (p n))
    (hDrift : ∀ n, Tendsto (y (p n).1) atTop atTop)
    {Y₀ : DLoc} (hy₀ : Y₀.1 0 = 0)
    {Z : Path} (hZ₀ : Z 0 = 0) :
    let x := backwardInitialMass y p u
    let f (n : ℕ) := Y (p n).1
    let a (n : ℕ) := (p n).2
    let d := physicalCycleDuration (-β) x f a
    let τ := pastClockCut d
    let S := physicalCycleSegments (-β) x f a (Real.exp (-u)) Y₀
    (∑' n, (d n : ℝ≥0∞)) < ⊤ →
    (∀ n t, τ n < t → Z t = cycleTails τ S n t) →
    (∀ t ≤ τ 0, Z t ≤ Real.exp (-u)) ∧ (∀ t ≥ τ 0, Z t =
      cellProcess (-β) (Real.exp (-u)) Y₀.1 ⊤ (t - τ 0)) := by
  dsimp only
  intro hsum hZ
  let x := backwardInitialMass y p u
  let f (n : ℕ) := Y (p n).1
  let a (n : ℕ) := (p n).2
  let d := physicalCycleDuration (-β) x f a
  let τ := pastClockCut d
  let S := physicalCycleSegments (-β) x f a (Real.exp (-u)) Y₀
  change (∑' n, (d n : ℝ≥0∞)) < ⊤ at hsum
  change ∀ n t, τ n < t → Z t = cycleTails τ S n t at hZ
  have hFin (n : ℕ) : upperPassage (a n) (f n).1 < ⊤ := by
    change upperPassage (a n) (Y (p n).1).1 < ⊤
    rw [hY]
    exact upperPassage_lt_top (hDrift n)
  have hxpos (n : ℕ) : 0 < x n := Real.exp_pos _
  have hcut (n : ℕ) : 0 < d n := by
    have hpos : 0 < (upperPassage (a n) (f n).1).toNNReal := by
      by_contra! h
      have hh : 0 < (f n).1 (upperPassage (a n) (f n).1).toNNReal := by
        change 0 < (Y (p n).1).1 (upperPassage (a n) (Y (p n).1).1).toNNReal
        rw [hY]
        exact hHeight n
      rw [le_antisymm h zero_le] at hh
      change 0 < (Y (p n).1).1 0 at hh
      rw [hY, hyz] at hh
      exact lt_irrefl _ hh
    simpa [d, physicalCycleDuration] using
      (eventTime_strictMono (α := -β) (f n).2 (hxpos n) hpos)
  have hτ := pastClockCut_strictAnti hcut hsum
  have htime := pastClockCut_tendsto hsum
  have htauEq (n : ℕ) : τ n = d n + τ (n + 1) := pastClockCut_eq_add hsum n
  have hbound (n : ℕ) : x n * Real.exp (a n) ≤ Real.exp (-u) := by
    have ha := level_le_at_upperPassage (f n).2 (hFin n)
    change a n ≤ (Y (p n).1).1 (upperPassage (a n) (Y (p n).1).1).toNNReal at ha
    rw [hY] at ha
    change a n ≤ cycleHeight y (p n) at ha
    change Real.exp (-u - ∑ i ∈ Finset.range (n + 1), cycleHeight y (p i)) * Real.exp (a n) ≤ _
    rw [← Real.exp_add, Real.exp_le_exp, Finset.sum_range_succ]
    have hn : 0 ≤ ∑ i ∈ Finset.range n, cycleHeight y (p i) :=
      Finset.sum_nonneg fun i _ => (hHeight i).le
    linarith
  have hx (n : ℕ) : x n ≤ Real.exp (-u) := by
    change Real.exp (-u - ∑ i ∈ Finset.range (n + 1), cycleHeight y (p i)) ≤ _
    rw [Real.exp_le_exp]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => (hHeight i).le)
  have hstart (n : ℕ) : cycleTails τ S n (τ n) =
      (match n with | 0 => Real.exp (-u) | k + 1 => x k) := by
    cases n with
    | zero =>
      change cellProcess (-β) (Real.exp (-u)) Y₀.1 ⊤ (τ 0 - τ 0) = Real.exp (-u)
      rw [tsub_self, ← eventTime_zero (α := -β) (x := Real.exp (-u)) (y := Y₀.1),
        cellProcess_eventTime Y₀.2 (Real.exp_pos _) ENNReal.coe_lt_top, hy₀, Real.exp_zero, mul_one]
    | succ n =>
      rw [cycleTails, prependCycle, ite_eq_left (hτ (Nat.lt_succ_self n))]
      change cellProcess (-β) (x n) (f n).1 ⊤ (τ (n + 1) - τ (n + 1)) = x n
      have hy0 : (f n).1 0 = 0 := by change (Y (p n).1).1 0 = _; rw [hY, hyz]
      rw [tsub_self, ← eventTime_zero (α := -β) (x := x n) (y := (f n).1),
        cellProcess_eventTime (f n).2 (hxpos n) ENNReal.coe_lt_top, hy0, Real.exp_zero, mul_one]
  constructor
  · intro t ht
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with hz | hz
    · rw [← hz, hZ₀]
      exact Real.exp_nonneg _
    · have hEx : ∃ n, τ n < t := (htime.eventually (Iio_mem_nhds hz)).exists
      have hn : 0 < Nat.find hEx := Nat.pos_of_ne_zero (fun h => ht.not_gt (by
        have h' := Nat.find_spec hEx
        rwa [h] at h'))
      obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hLower : τ (n + 1) < t := by
        have h' := Nat.find_spec hEx
        rwa [hn'] at h'
      have hUpper : t ≤ τ n := le_of_not_gt (Nat.find_min hEx (by rw [hn']; exact Nat.lt_succ_self _))
      rw [hZ (n + 1) t hLower, cycleTails, prependCycle]
      rcases hUpper.lt_or_eq with hlt | heq
      · rw [ite_eq_left hlt]
        change cellProcess (-β) (x n) (f n).1 ⊤ (t - τ (n + 1)) ≤ _
        have htime' : t - τ (n + 1) < d n := (tsub_lt_iff_right hLower.le).mpr
          (hlt.trans_eq (htauEq n))
        exact (cellProcess_le_before_passage (f n).2 (hxpos n) (hFin n) htime').trans (hbound n)
      · subst t
        rw [ite_eq_right (lt_irrefl _), hstart]
        cases n with
        | zero => exact le_rfl
        | succ n => exact hx n
  · intro t ht
    rcases ht.lt_or_eq with hlt | heq
    · exact hZ 0 t hlt
    · subst t
      rw [hZ 1 (τ 0) (hτ (Nat.lt_succ_self 0)), cycleTails, prependCycle, ite_eq_right (lt_irrefl _)]
      rfl

/-- Prepending a path bounded by the passage level shifts the upper passage
of the future path by the initial time delay. -/
theorem upperPassage_eq_add_of_tail {Z X : Path} {a : ℝ} {b : ℝ≥0}
    (hPast : ∀ t ≤ b, Z t ≤ a) (hTail : ∀ t ≥ b, Z t = X (t - b))
    (hfin : upperPassage a X < ⊤) :
    upperPassage a Z = ((b + (upperPassage a X).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  let T := (upperPassage a X).toNNReal
  have hT : (T : ℝ≥0∞) = upperPassage a X := ENNReal.coe_toNNReal hfin.ne
  have hFor (t : ℝ≥0) : upperPassage a Z < (t : ℝ≥0∞) ↔ b + T < t := by
    rw [upperPassage_lt_iff]
    constructor
    · rintro ⟨r, hr, hz⟩
      have hbr : b < r := lt_of_not_ge fun h => hz.not_ge (hPast r h)
      have hx : a < X (r - b) := (hTail r hbr.le) ▸ hz
      have hTr : T ≤ r - b := ENNReal.coe_le_coe.mp (hT.trans_le (upperPassage_le_of_lt hx))
      calc
        b + T ≤ b + (r - b) := add_le_add_right hTr b
        _ = r := add_tsub_cancel_of_le hbr.le
        _ < t := hr
    · intro ht
      have hbt : b ≤ t := (le_add_of_nonneg_right (show 0 ≤ T from zero_le)).trans ht.le
      have hlt : T < t - b := lt_tsub_iff_right.mpr (by simpa [add_comm] using ht)
      obtain ⟨r, hr, hx⟩ := upperPassage_lt_iff.mp
        (hT ▸ ENNReal.coe_lt_coe.mpr hlt)
      refine ⟨b + r, ?_, ?_⟩
      · calc
          b + r < b + (t - b) := add_lt_add_right hr b
          _ = t := add_tsub_cancel_of_le hbt
      · rw [hTail _ (le_add_of_nonneg_right zero_le), add_tsub_cancel_left]
        exact hx
  have hZfin := ((hFor _).mpr (lt_add_of_pos_right (b + T) zero_lt_one)).trans ENNReal.coe_lt_top
  change upperPassage a Z = ((b + T : ℝ≥0) : ℝ≥0∞)
  apply le_antisymm
  · refine le_of_not_gt fun h => ?_
    have ht := (hFor (upperPassage a Z).toNNReal).mpr
      (ENNReal.coe_lt_coe.mp (h.trans_eq (ENNReal.coe_toNNReal hZfin.ne).symm))
    exact (lt_irrefl _) (ht.trans_eq (ENNReal.coe_toNNReal hZfin.ne))
  · exact le_of_not_gt (fun h => (lt_irrefl _ ((hFor _).mp h)))

private theorem ae_equilibrium_past {c c' : Characteristics} {ω β : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hy : IsDriver c' y ζ μ)
    (hn : ¬ IsLatticeProcess y μ) (hβ : 0 < β) :
    ∀ᵐ w : EquilibriumAssemblySample Ω ∂equilibriumAssemblyLaw μ y,
      (∀ n, 0 < cycleHeight y (w.1 n) ∧ Tendsto (y (w.1 n).1) atTop atTop) ∧
        (∑' n, (physicalCycleDuration (-β) (backwardInitialMass y w.1 w.2.2)
          (fun i => N4.driverPath hy (w.1 i).1) (fun i => (w.1 i).2) n : ℝ≥0∞)) < ⊤ := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let E := equilibriumCycleLaw μ y
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hn).1
  have hpos : ∀ᵐ p ∂ρ, 0 < cycleHeight y p :=
    (ae_map_iff (measurable_cycleHeight hy).aemeasurable measurableSet_Ioi).mp
      (renewalStepLaw_properties hc hs hy hn).2.1
  have hD := ((shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2)
  have hpair := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := expMeasure 1)).ae hD
  have hcoords : ∀ᵐ p ∂P, ∀ n, 0 < cycleHeight y (p n) ∧ Tendsto (y (p n).1) atTop atTop := by
    refine ae_all_iff.mpr fun n => ?_
    have he : MeasurePreserving (fun p : ℕ → Ω × ℝ => p n) P ρ :=
      ⟨measurable_pi_apply n, Measure.infinitePi_map_eval _ _⟩
    exact he.quasiMeasurePreserving.ae (hpos.and hpair)
  have hAll := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := E)).ae
    (hcoords.and (ae_backwardCycleClock_sum_lt_top hc hs hy hn hβ))
  filter_upwards [hAll] with w hw
  refine ⟨hw.1, ?_⟩
  simp_rw [physicalCycleDuration_backward_eq hy, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2

private theorem ae_equilibrium_center {c : Characteristics} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ)
    (hD : ∀ᵐ w ∂μ, Tendsto (y w) atTop atTop)
    (hJ : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0) :
    ∀ᵐ p ∂equilibriumCycleLaw μ y,
      0 < p.2 ∧ Tendsto (y p.1.1) atTop atTop ∧ ∀ s, 0 < s → signedJump (y p.1.1) s ≤ 0 := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  unfold equilibriumCycleLaw
  apply Measure.ae_smul_measure
  have hD' := (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := (volume : Measure ℝ))).ae
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := expMeasure 1)).ae (hD.and hJ))
  have hAge : ∀ᵐ p ∂ρ.prod (volume : Measure ℝ), p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := (volume : Measure ℝ))).ae
      (by simpa only [mem_singleton_iff] using (measure_eq_zero_iff_ae_notMem.mp
        (measure_singleton (0 : ℝ) : (volume : Measure ℝ) ({0} : Set ℝ) = 0)))
  filter_upwards [ae_restrict_of_ae hD', ae_restrict_of_ae hAge,
    ae_restrict_mem (μ := ρ.prod volume) (measurableSet_cycleWindow hy)] with p hp ha hp'
  exact ⟨lt_of_le_of_ne hp'.1 ha.symm, hp⟩

private noncomputable def centerRestart {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (α : ℝ) (p : (Ω × ℝ) × ℝ) : Path :=
  cellProcess α 1
    (DLoc.shift (upperPassage p.2 (y p.1.1)).toNNReal (N4.driverPath hy p.1.1)).1 ⊤

private theorem map_centerRestart {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ) (α : ℝ)
    (hD : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (hJ : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0)
    (hE : IsProbabilityMeasure (equilibriumCycleLaw μ y)) :
    (equilibriumCycleLaw μ y).map (centerRestart hy α) =
      μ.map (fun w => cellProcess α 1 (y w) ⊤) := by
  let _ := hy.isProbabilityMeasure
  let E : (Ω × ℝ) × ℝ ≃ᵐ Ω × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ν := ((expMeasure 1).prod volume).restrict {p : ℝ × ℝ | p.2 ∈ Ico 0 p.1}
  let _ : SFinite ν := inferInstanceAs (SFinite (((expMeasure 1).prod volume).restrict
    {p : ℝ × ℝ | p.2 ∈ Ico 0 p.1}))
  let m := (ENNReal.ofReal (∫ h, h ∂renewalStepLaw μ y))⁻¹
  let K (f : DLoc) := cellProcess α 1 f.1 ⊤
  let R (p : Ω × (ℝ × ℝ)) :=
    DLoc.shift (upperPassage p.2.2 (y p.1)).toNNReal (N4.driverPath hy p.1)
  have hK : Measurable K := measurable_pi_iff.mpr fun _ =>
    measurable_cellProcess_top measurable_id measurable_const (fun _ => zero_lt_one)
      measurable_const α
  have hR : Measurable R := DLoc.measurable_shift.comp
    ((ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_snd.snd
      (fun t => (hy.measurable t).comp measurable_fst) (fun p => hy.cadlag p.1))).prodMk
        ((N4.measurable_driverPath hy).comp measurable_fst))
  have hmapE : (equilibriumCycleLaw μ y).map E = m • μ.prod ν :=
    equilibriumCycleLaw_map_prodAssoc hy (hD.mono fun _ hw => hw.2) hJ
  have hnorm : m * ν univ = 1 := by
    have hh := congrArg (fun M : Measure (Ω × (ℝ × ℝ)) => M univ) hmapE
    rw [Measure.map_apply E.measurable MeasurableSet.univ, preimage_univ, measure_univ,
      Measure.smul_apply, smul_eq_mul, Measure.prod_apply MeasurableSet.univ] at hh
    simpa only [preimage_univ, lintegral_const, measure_univ, mul_one] using hh.symm
  have hm (p : ℝ × ℝ) : μ.map (fun w => R (w, p)) = μ.map (N4.driverPath hy) :=
    map_fixedPassage_future hy hD p.2
  change (equilibriumCycleLaw μ y).map ((K ∘ R) ∘ E) = μ.map (K ∘ N4.driverPath hy)
  rw [← Measure.map_map (hK.comp hR) E.measurable, hmapE,
    Measure.map_smul _ (hK.comp hR).aemeasurable, ← Measure.map_map hK (N4.measurable_driverPath hy)]
  ext S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (hK.comp hR) hS,
    Measure.prod_apply_symm ((hK.comp hR) hS)]
  have he (p : ℝ × ℝ) : μ ((fun w => (w, p)) ⁻¹' ((K ∘ R) ⁻¹' S)) =
      (μ.map (N4.driverPath hy)).map K S := by
    change μ ((fun w => K (R (w, p))) ⁻¹' S) = _
    have hr : Measurable (fun w : Ω => R (w, p)) := hR.comp measurable_prodMk_right
    calc
      _ = (μ.map (K ∘ fun w => R (w, p))) S := (Measure.map_apply (hK.comp hr) hS).symm
      _ = _ := by rw [← Measure.map_map hK hr, hm p]
  simp_rw [he, lintegral_const]
  rw [mul_left_comm _ _ (ν univ), hnorm, mul_one]

/-- For the equilibrium entrance realization, the path restarted at the
reference mass one has the positive-start law at mass one. -/
theorem exists_entrance_reference_restart {c c' : Characteristics} {ω α : ℝ}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hα : α < 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hn : ¬ IsLatticeProcess y μ)
    (hJ : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0) :
    ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (Z : A → Path),
      IsEntranceLaw c' α Z ρ ∧ (∀ᵐ w ∂ρ, ∀ t > 0, 0 < Z w t) ∧
        (∀ᵐ w ∂ρ, upperPassage 1 (Z w) < ⊤) ∧
        ρ.map (fun w t => Z w ((upperPassage 1 (Z w)).toNNReal + t)) =
          μ.map (fun w => cellProcess α 1 (y w) ⊤) := by
  let β := -α
  have hβ : 0 < β := neg_pos.mpr hα
  have hαβ : α = -β := (neg_neg α).symm
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let P := Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1))
  let E := equilibriumCycleLaw μ y
  let _ : IsProbabilityMeasure E := (equilibriumCycleLaw_isProbability hc hs hy hn).1
  let M := equilibriumAssemblyLaw μ y
  let _ : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (P.prod E))
  obtain ⟨B, hB, hB₁, Z, hmZ, hcad, htail⟩ :=
    exists_equilibrium_concatenation hc hs hy hn hβ
  let ρ := M.comap (Subtype.val : B → _)
  have hemb : ρ.map (Subtype.val : B → _) = M := by
    rw [map_comap_subtype_coe hB]
    have hae : ∀ᵐ w ∂M, w ∉ Bᶜ :=
      (measure_eq_zero_iff_ae_notMem (μ := M) (s := Bᶜ)).1 ((prob_compl_eq_zero_iff hB).mpr hB₁)
    exact Measure.restrict_eq_self_of_ae_mem (hae.mono fun _ hw => by simpa using hw)
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, measure_univ]
      using congrArg (fun Q : Measure (EquilibriumAssemblySample Ω) => Q univ) hemb
  have hD := shifted_driver_tendsto_atTop hc hs hy
  refine ⟨B, inferInstance, ρ, Z, ?_, ?_⟩
  · rw [hαβ]
    refine isEntranceLaw_of_one_driver hy (shift_positive_mean hc hs).1 hρ hmZ
      (ae_of_all _ fun w => (hcad w).1) ?_
    intro j s g hg hgB
    exact tendsto_entrance_observations hc hs hy hn hβ hB hB₁ hmZ
      (fun w => (hcad w).1) htail (fun w => (hcad w).2) j s g hg hgB
  have hPast := (ae_restrict_iff_subtype hB).mp
    (ae_restrict_of_ae (ae_equilibrium_past hc hs hy hn hβ))
  have hCenter := (ae_restrict_iff_subtype hB).mp (ae_restrict_of_ae
    ((Measure.quasiMeasurePreserving_snd (μ := P) (ν := E)).ae
      (ae_equilibrium_center hy (hD.mono fun _ hw => hw.2) hJ)))
  have hPositive : ∀ᵐ w : B ∂ρ, ∀ t > 0, 0 < Z w t := by
    filter_upwards [hPast, hCenter] with w hw hw₀
    let x := backwardInitialMass y w.1.1 w.1.2.2
    let f (n : ℕ) := N4.driverPath hy (w.1.1 n).1
    let d := physicalCycleDuration (-β) x f (fun i => (w.1.1 i).2)
    let τ := pastClockCut d
    let S := physicalCycleSegments (-β) x f (fun i => (w.1.1 i).2)
      (Real.exp (-w.1.2.2)) (N4.driverPath hy w.1.2.1.1)
    have hS (n : ℕ) (r : ℝ≥0) : 0 < S n r := by
      cases n with
      | zero =>
        let f₀ := N4.driverPath hy w.1.2.1.1
        exact (cellProcess_pos_iff (α := -β) f₀.2 (Real.exp_pos _) _).mpr (by
          rw [lampertiTotal_eq_top_of_tendsto (y := f₀.1) hβ.le hw₀.2.1]
          exact ENNReal.coe_lt_top)
      | succ n =>
        exact (cellProcess_pos_iff (α := -β) (f n).2 (Real.exp_pos _) _).mpr (by
          rw [lampertiTotal_eq_top_of_tendsto (y := (f n).1) hβ.le (hw.1 n).2]
          exact ENNReal.coe_lt_top)
    have ht (n : ℕ) (r : ℝ≥0) : 0 < cycleTails τ S n r := by
      induction n with
      | zero => exact hS 0 r
      | succ n ih =>
        rw [cycleTails, prependCycle]
        split
        · exact hS (n + 1) r
        · exact ih
    intro t ht₀
    obtain ⟨n, hn⟩ := ((pastClockCut_tendsto hw.2).eventually (Iio_mem_nhds ht₀)).exists
    rw [htail w n t hn]
    exact ht n t
  refine ⟨hPositive, ?_⟩
  let R := centerRestart hy α
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    intro t
    apply measurable_cellProcess_top _ measurable_const (fun _ => zero_lt_one) measurable_const
    exact DLoc.measurable_shift.comp
      ((ENNReal.measurable_toNNReal.comp (measurable_upperPassage (y := fun p : (Ω × ℝ) × ℝ => y p.1.1) measurable_snd
        (fun s => (hy.measurable s).comp (measurable_fst.comp measurable_fst))
          (fun p => hy.cadlag p.1.1))).prodMk
        ((N4.measurable_driverPath hy).comp (measurable_fst.comp measurable_fst)))
  have he : ∀ᵐ w : B ∂ρ, upperPassage 1 (Z w) < ⊤ ∧
      (fun t => Z w ((upperPassage 1 (Z w)).toNNReal + t)) = ((R ∘ Prod.snd) ∘ Subtype.val) w := by
    filter_upwards [hPast, hCenter] with w hw hw₀
    let u := w.1.2.2
    let v := w.1.2.1.1
    let x := Real.exp (-u)
    let T := (upperPassage u (y v)).toNNReal
    let X := cellProcess α x (y v) ⊤
    let τ := pastClockCut (physicalCycleDuration (-β) (backwardInitialMass y w.1.1 u)
      (fun i => N4.driverPath hy (w.1.1 i).1) (fun i => (w.1.1 i).2)) 0
    have hu : 0 < u := hw₀.1
    obtain ⟨hp, ht⟩ := pastClockCut_below_center (y := y) w.1.1 (N4.driverPath hy) (fun _ => rfl)
      hy.zero (fun n => (hw.1 n).1) (fun n => (hw.1 n).2) (hy.zero v) (hcad w).2
      hw.2 (htail w)
    have hPast' : ∀ t ≤ τ, Z w t ≤ 1 := fun t h => (hp t h).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))
    have hTail' : ∀ t ≥ τ, Z w t = X (t - τ) := by
      intro t ht'
      change Z w t = cellProcess α x (y v) ⊤ (t - τ)
      rw [hαβ]
      exact ht t ht'
    have hOne : x * Real.exp u = 1 := by
      change Real.exp (-u) * Real.exp u = 1
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hU : upperPassage 1 X = (eventTime α x (y v) T : ℝ≥0∞) := by
      rw [← hOne]
      exact upperPassage_cellProcess (hy.cadlag v) (Real.exp_pos _) hα.le hw₀.2.1
    have hτ : upperPassage 1 (Z w) = ((τ + eventTime α x (y v) T : ℝ≥0) : ℝ≥0∞) := by
      rw [upperPassage_eq_add_of_tail hPast' hTail' (by rw [hU]; exact ENNReal.coe_lt_top),
        hU, ENNReal.toNNReal_coe]
    have hhit := eq_at_upperPassage_of_noPosJump (hy.cadlag v) (hy.zero v) hw₀.2.2 hu
      (upperPassage_lt_top hw₀.2.1)
    refine ⟨hτ ▸ ENNReal.coe_lt_top, ?_⟩
    funext t
    rw [hτ, ENNReal.toNNReal_coe, add_assoc,
      hTail' _ (le_add_of_nonneg_right zero_le), add_tsub_cancel_left]
    have hr := N6.cellProcess_restart_eventTime (α := α) (ζ := ⊤) (hy.cadlag v)
      (show 0 < x from Real.exp_pos _) (a := T) ENNReal.coe_lt_top t
    rw [ENNReal.top_sub_coe, show y v T = u from hhit, hOne] at hr
    exact hr
  refine ⟨he.mono fun _ hw => hw.1, ?_⟩
  rw [Measure.map_congr (he.mono fun _ hw => hw.2), ← Measure.map_map (hR.comp measurable_snd) measurable_subtype_coe,
    hemb, ← Measure.map_map hR measurable_snd]
  change ((P.prod E).map Prod.snd).map R = _
  rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact map_centerRestart hy α hD hJ inferInstance

end GrowthFragmentationMartingales.N28
