/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.PointedCycleHeight
public import GrowthFragmentationMartingales.Proofs.T68.MarkedLimitLaw
public import GrowthFragmentationMartingales.Proofs.Theorem4_2
public import GrowthFragmentationMartingales.Proofs.Theorem4_7
public import GrowthFragmentationMartingales.Proofs.ExistsMarkedDriver

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private theorem kappaTheta_shifts_exist {θ : ℝ} (hθ : 1 < θ)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL) :
    ∃ cp cm : Characteristics, cp.IsShiftOf cL (θ+3/2) ∧ cm.IsShiftOf cL (θ+1/2) := by
  have hθ0 : 1/2 < θ := by linarith
  obtain ⟨hu,hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp,hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm,hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1
    (hfinite ⟨by linarith, by linarith⟩)
  exact ⟨cp,cm,hp,hm⟩

private theorem kappaTheta_cutoff_admissible {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ ≤ 3/2)
    {cL : Characteristics} (hL : IsKappaThetaCell θ cL) :
    cL.IsAdmissible (θ+3/2) ∧ cL.IsLowerRoot (θ+1/2) (θ+3/2) := by
  obtain ⟨c',hc',ha,hb⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθ,hθ'⟩
  have he := P66.kappaThetaCell_unique hθ hL hc'
  exact he.symm ▸ ⟨ha,hb⟩

private theorem transfer_cycleHeight_tagged
    {V : Type*} {Ω Ω' : Type} [MeasurableSpace V] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure V} {ν : Measure Ω} {P : Measure (Ω' × (ℕ → ℕ))}
    {Y : ℕ → V → Path} {cL d : Characteristics} {α : ℝ} {a : ℝ≥0}
    {μ' : Measure Ω'} {ξ : Ω' → Ulam → Path} {ζ : Ω' → Ulam → ℝ≥0∞}
    {y : Ω → Path} {N : Ω → ℝ≥0 → ℕ}
    (hξ : IsCellDriving cL ξ ζ μ') (hy : IsDriver d y (fun _ => ⊤) ν)
    (hTag : ∀ G : (ℝ≥0 → ℝ × ℕ) → ℝ≥0∞, Measurable G →
      ∫⁻ p, G (taggedPath α 1 (ξ p.1) (ζ p.1) p.2) ∂P =
        ∫⁻ w, G (spinePath α (y w) (N w)) ∂ν)
    (h : TendstoInLaw atTop μ Y ν (fun w t => cellProcess α 1 (y w) ⊤ (a*t))) :
    TendstoInLaw atTop μ Y P (fun p t => (taggedPath α 1 (ξ p.1) (ζ p.1) p.2 (a*t)).1) := by
  let Z (w : Ω) t := cellProcess α 1 (y w) ⊤ (a*t)
  let Z' (p : Ω' × (ℕ → ℕ)) t := (taggedPath α 1 (ξ p.1) (ζ p.1) p.2 (a*t)).1
  let F (z : ℝ≥0 → ℝ × ℕ) : Path := fun t => (z (a*t)).1
  have hF : Measurable F := measurable_pi_iff.mpr fun t =>
    measurable_fst.comp (measurable_pi_apply _)
  have hm : Measurable Z' := hF.comp (N21.measurable_taggedPath hξ)
  have hmZ : Measurable Z := measurable_pi_iff.mpr fun t =>
    N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hy)
      measurable_const measurable_const α
  have hsp (w : Ω) : F (spinePath α (y w) (N w)) = Z w := by
    funext t
    dsimp only [F,Z]
    unfold spinePath
    split
    · rfl
    · rename_i hdead
      rw [N5.cellProcess_eq_inverse (hy.cadlag w) zero_lt_one]
      have hscale : N5.clockScale α 1 = 1 := by simp [N5.clockScale]
      rw [hscale,one_mul,ite_eq_right hdead]
  have hlaw : P.map Z' = ν.map Z := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg hm,lintegral_map hg hmZ]
    simpa only [Function.comp_def,hsp] using hTag (g ∘ F) (hg.comp hF)
  apply tendstoInLaw_of_rightContinuous_map_eq h hm _ hlaw
  apply ae_of_all
  intro p t
  by_cases ha : a = 0
  · simpa only [Z',ha,zero_mul] using
      (continuousWithinAt_const (b := (taggedPath α 1 (ξ p.1) (ζ p.1) p.2 0).1))
  · exact (taggedMass_rightContinuous (fun u => (hξ.isDriver u).cadlag p.1) p.2 (a*t)).comp
      (show ContinuousWithinAt (fun t : ℝ≥0 => a*t) (Ioi t) t from
        (continuous_const.mul continuous_id).continuousWithinAt)
      (fun s hs => show a*t < a*s from mul_lt_mul_of_pos_left hs (pos_of_ne_zero ha))

/-- The infinite Boltzmann distinguished cycle converges in height time
to the upper-tilted tagged mass, at the speed in Theorem 6.8. -/
theorem tendstoInLaw_infinite_taggedPath_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw (1-θ) 1 ξ ζ μ (θ+3/2) P) :
    TendstoInLaw atTop U
      (fun l => infiniteLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      P (fun p t => (taggedPath (1-θ) 1 (ξ p.1) (ζ p.1) p.2
        (Real.toNNReal (2*cq c θ / aq q γ * t))).1) := by
  obtain ⟨ha,_⟩ := kappaTheta_cutoff_admissible (by linarith : 1/2 < θ) hq.2.2.2.2.1.le hL
  obtain ⟨cp,cm,hp,hm⟩ := kappaTheta_shifts_exist hθ hL
  obtain ⟨Ω',mΩ',ν,y,N,hy⟩ := existsMarkedDriver_proof cL (θ+3/2) (θ+3/2) ha (Or.inl rfl)
  let : MeasurableSpace Ω' := mΩ'
  have hy' := isDriver_of_markedDriver ha.2.2.2.1 hp hy
  have h := tendstoInLaw_infinite_layerPath_of_proposition6_6_driver h66 hq hθ hL hp hm U hU hy'
  have hs : 0 ≤ 2*cq c θ / aq q γ := by
    have := P66.cq_pos hq
    unfold aq
    positivity
  simp_rw [Real.toNNReal_mul hs,Real.toNNReal_coe]
  exact transfer_cycleHeight_tagged hξ hy'
    (theorem4_2_proof cL (θ+3/2) (1-θ) ha Ω μ ξ ζ hξ P hP Ω' ν y N hy).1 h

/-- The pointed Boltzmann distinguished cycle converges in height time
to the area-tilted tagged mass, at the speed in Theorem 6.8. -/
theorem tendstoInLaw_pointed_taggedPath_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1-θ) 1 (ξ w) (ζ w) (θ+1/2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ (θ+1/2) Ar P) :
    TendstoInLaw atTop (pointedBoltzmannLaw q)
      (fun l => pointedLayerPath l ((l : ℝ) ^ (θ-1)).toNNReal)
      P (fun p t => (taggedPath (1-θ) 1 (ξ p.1) (ζ p.1) p.2
        (Real.toNNReal (2*cq c θ / aq q γ * t))).1) := by
  obtain ⟨ha,hl⟩ := kappaTheta_cutoff_admissible (by linarith : 1/2 < θ) hq.2.2.2.2.1.le hL
  obtain ⟨cp,cm,hp,hm⟩ := kappaTheta_shifts_exist hθ hL
  obtain ⟨Ω',mΩ',ν,y,N,hy⟩ := existsMarkedDriver_proof cL (θ+3/2) (θ+1/2) ha (Or.inr hl)
  let : MeasurableSpace Ω' := mΩ'
  have hy' := isDriver_of_markedDriver hl.2.2.1 hm hy
  have h := tendstoInLaw_pointed_layerPath_of_proposition6_6_driver h66 hq hθ hL hp hm hy'
  have hs : 0 ≤ 2*cq c θ / aq q γ := by
    have := P66.cq_pos hq
    unfold aq
    positivity
  simp_rw [Real.toNNReal_mul hs,Real.toNNReal_coe]
  exact transfer_cycleHeight_tagged hξ hy'
    (theorem4_7_proof cL (θ+3/2) (θ+1/2) (1-θ) ha hl Ω μ ξ ζ hξ Ar hAr P hP Ω' ν y N hy).1 h

end GrowthFragmentationMartingales.T68
