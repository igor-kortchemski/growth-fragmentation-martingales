/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.RestartSeedAvoidance
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryRestartSeed

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68

private theorem exists_small_reciprocal_nat {d : ℝ} (hd : 0 < d) :
    ∃ j : ℕ, 1 / ((j : ℝ)+1) ≤ d := by
  obtain ⟨j,hj⟩ := exists_nat_ge (1/d)
  exact ⟨j,(div_le_iff₀ (by positivity)).mpr (by
    have H := (div_le_iff₀ hd).mp hj
    nlinarith)⟩

/-- The restarted map and calibrated height clock can be represented
at every positive perimeter on one seed. The exceptional set is fixed
before a sequence of positive perimeters is selected. -/
theorem exists_calibrated_restart_seed
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {C D : Type} [MeasurableSpace C] [StandardBorelSpace C]
    [MeasurableSpace D] [StandardBorelSpace D]
    {μ : ℕ → Measure C} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure D} [IsProbabilityMeasure ν]
    (d : ℕ → ℝ) (hdpos : ∀ l > 0, 0 < d l)
    (F H : ℕ → C → ℕ → ℕ) (y : D → Path) (ζ : D → ℝ≥0∞)
    (hlive : ∀ᵐ w ∂ν, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)))
    (hErr : ∀ {f b T ε : ℝ}, 0 < f → 0 < b → 0 ≤ T → 0 < ε →
      Tendsto (fun n => μ n {u |
        (∀ i ≤ ⌊((n+1 : ℕ) : ℝ)*d (n+1)*T⌋₊,
          f ≤ (F n u i : ℝ) / (n+1 : ℕ) ∧ (F n u i : ℝ) / (n+1 : ℕ) ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ (n+1) (d (n+1)) t (F n u) (H n u)|})
        atTop (𝓝 0)) :
    let a n := Real.toNNReal (((n+1 : ℕ) : ℝ) * d (n+1))
    let u n w i := (F n w i : ℝ) / (n+1 : ℕ)
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let Z w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    TendstoInLaw atTop μ (fun n w => meshPath (a n) (u n w)) ν Z →
    let P := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
    ∃ (X : ℕ → unitInterval × unitInterval → C) (L : unitInterval × unitInterval → D),
      (∀ n, MeasurePreserving (X n) P (μ n)) ∧ MeasurePreserving L P ν ∧
      ∀ᵐ w ∂P, ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop →
        J1Tendsto (fun n => meshPath (a (p n)) (u (p n) (X (p n) w))) (Z (L w)) ∧
        ∀ T ∈ beforeAbsorption (τ (L w)), TendstoUniformlyOn
          (fun n => meshPath (a (p n)) (fun j =>
            (H (p n) (X (p n) w) j : ℝ≥0) / (d (p n+1)).toNNReal))
          (calibratedHeight θ (y (L w)) qtime speed) atTop (Iic T) := by
  intro a u qtime speed τ Z h P
  obtain ⟨hqtime,hspeed,hfactor⟩ := reciprocal_clock_factor hq hθ
  let I := ℕ × ℕ × ℚ × ℕ
  let floor (z : I) := 1 / ((z.1 : ℝ)+1)
  let cap (z : I) := (z.2.1 : ℝ)+1
  let horizon (z : I) := max 0 (z.2.2.1 : ℝ)
  let tol (z : I) := 1 / ((z.2.2.2 : ℝ)+1)
  let B (z : I) (n : ℕ) := {u |
    (∀ i ≤ ⌊((n+1 : ℕ) : ℝ)*d (n+1)*horizon z⌋₊,
      floor z ≤ (F n u i : ℝ) / (n+1 : ℕ) ∧ (F n u i : ℝ) / (n+1 : ℕ) ≤ cap z) ∧
    ∃ t ∈ Icc (0:ℝ) (horizon z),
      tol z ≤ |watchReciprocalError q γ (n+1) (d (n+1)) t (F n u) (H n u)|}
  have hB (z : I) : Tendsto (fun n => μ n (B z n)) atTop (𝓝 0) :=
    hErr (show 0 < floor z by dsimp [floor]; positivity) (show 0 < cap z by dsimp [cap]; positivity)
      (show 0 ≤ horizon z from le_max_left _ _) (show 0 < tol z by dsimp [tol]; positivity)
  obtain ⟨X,L,hX,hL,hconv⟩ := exists_restart_input_coupling_avoiding h B hB
  refine ⟨X,L,hX,hL,?_⟩
  have hprofiles := hL.quasiMeasurePreserving.ae hlive
  filter_upwards [hconv,hprofiles] with w ⟨hJ,havoid⟩ ⟨hy,hcell⟩ p hp
  have hsub := T68R.j1Tendsto_comp_perimeter hJ hp
  refine ⟨hsub,fun T hT => ?_⟩
  obtain ⟨ε,hε,hl,hln⟩ := eventually_live_lower_bound hy hqtime hT hsub
  refine tendstoUniformlyOn_accumulatedHeight hy hcell hqtime hspeed hT
    (fun n => meshPath (a (p n)) (u (p n) (X (p n) w)))
    (fun n => K4Clocks.isCadlag_natFloorPath (a (p n) : ℝ) (a (p n)).2 (u (p n) (X (p n) w)))
    hsub hε hl hln _ ?_
  obtain ⟨v,hTv,hvτ⟩ := exists_between (show (T : ℝ≥0∞) < τ (L w) from hT)
  have hvTop : v ≠ ⊤ := ne_of_lt (hvτ.trans_le le_top)
  have hv : T < v.toNNReal :=
    ENNReal.coe_lt_coe.mp (by simpa only [ENNReal.coe_toNNReal hvTop] using hTv)
  obtain ⟨Q,hTQ,hQv⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hv)
  have hQ : 0 ≤ (Q : ℝ) := T.2.trans hTQ.le
  let R := Real.toNNReal Q
  have hR : R ∈ beforeAbsorption (τ (L w)) := by
    have H : R ≤ v.toNNReal := NNReal.coe_le_coe.mp (by simpa only [R,Real.coe_toNNReal _ hQ] using hQv.le)
    change (R : ℝ≥0∞) < τ (L w)
    exact (ENNReal.coe_le_coe.mpr H).trans_lt (by rwa [ENNReal.coe_toNNReal hvTop])
  have hXcad := isCadlag_comp_monotone hcell (continuous_const.mul continuous_id)
    (fun s t hst => mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ qtime))
  obtain ⟨f,hf,_,hlow⟩ := eventually_live_lower_bound hy hqtime hR hsub
  obtain ⟨b,hup⟩ := eventually_mesh_upper_bound hXcad hsub R
  obtain ⟨j,hj⟩ := exists_small_reciprocal_nat hf
  obtain ⟨l,hl⟩ := exists_nat_ge b
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨v',hv'⟩ := exists_small_reciprocal_nat hη
  let z : I := (j,l,Q,v')
  have hz : horizon z = R := by
    change max 0 (Q : ℝ) = ((Real.toNNReal (Q : ℝ) : ℝ≥0) : ℝ)
    rw [max_eq_right hQ,Real.coe_toNNReal _ hQ]
  filter_upwards [hp.eventually (havoid z),hlow,hup] with n hn hnlo hnhi t ht
  have ha' : 0 < ((p n+1 : ℕ) : ℝ) * d (p n+1) :=
    mul_pos (by positivity) (hdpos (p n+1) (Nat.succ_pos (p n)))
  have ha : 0 < a (p n) := Real.toNNReal_pos.mpr ha'
  have herr : |watchReciprocalError q γ (p n+1) (d (p n+1)) t
      (F (p n) (X (p n) w)) (H (p n) (X (p n) w))| < tol z := by
    apply lt_of_not_ge
    intro hbad
    apply hn
    refine ⟨fun i hi => ?_,t,⟨t.2,?_⟩,hbad⟩
    · rw [hz] at hi
      have hidx : (i : ℝ≥0) / a (p n) ≤ R := by
        apply (div_le_iff₀ ha).mpr
        apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_mul,show (a (p n) : ℝ) = _ from Real.coe_toNNReal _ ha'.le,
          mul_comm (R : ℝ)]
        exact (by exact_mod_cast hi : (i : ℝ) ≤
          (⌊((p n+1 : ℕ) : ℝ)*d (p n+1)*R⌋₊ : ℕ)).trans (Nat.floor_le (mul_nonneg ha'.le R.2))
      have h1 := hnlo _ hidx
      have h2 := hnhi _ hidx
      rw [meshPath_index ha] at h1 h2
      exact ⟨hj.trans h1,h2.trans (hl.trans (by dsimp [cap,z]; linarith))⟩
    · exact (NNReal.coe_le_coe.mpr ht).trans (hTQ.le.trans (le_max_right _ _))
  have hh := watchReciprocalError_eq_mesh q γ (p n+1) (hdpos (p n+1) (Nat.succ_pos (p n)))
    (F (p n) (X (p n) w)) (H (p n) (X (p n) w)) t
  dsimp only at hh
  rw [hh] at herr
  rw [Real.dist_eq,zero_sub,abs_neg,hfactor]
  exact herr.trans_le hv'

end GrowthFragmentationMartingales.T68W
