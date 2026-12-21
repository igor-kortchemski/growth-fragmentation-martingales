/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Lemma4_3
public import GrowthFragmentationMartingales.Proofs.S42.EntranceRestart
public import GrowthFragmentationMartingales.Proofs.S42.EarlyDaughters
public import GrowthFragmentationMartingales.Proofs.S42.PopulationRightTail
public import GrowthFragmentationMartingales.Proofs.S42.SpinePopulationReadback
public import GrowthFragmentationMartingales.Proofs.S42.SpineLabelCoverage
public import GrowthFragmentationMartingales.Proofs.S42.LabelPopulation
public import GrowthFragmentationMartingales.Proofs.S42.JointSideLaw
public import GrowthFragmentationMartingales.Proofs.S42.TaggedJumpReadback
public import GrowthFragmentationMartingales.Proofs.S42.TaggedIntervalRanks
public import GrowthFragmentationMartingales.Proofs.S42.SideTimeMatching
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRegularity
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRestartLaw
public import GrowthFragmentationMartingales.Proofs.S42.TaggedCadlag
public import GrowthFragmentationMartingales.Proofs.S42.EveDiscount
public import GrowthFragmentationMartingales.Proofs.S42.RestartedSideFamilies
public import GrowthFragmentationMartingales.Proofs.S42.RestartedSideLaw
public import GrowthFragmentationMartingales.Proofs.S42.EveCutConvergence
public import GrowthFragmentationMartingales.Proofs.S42.EntranceEveLaw
public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema
public import GrowthFragmentationMartingales.Proofs.S42.TiltedSideSuprema
public import GrowthFragmentationMartingales.Proofs.S42.SideAgeEvaluation
public import GrowthFragmentationMartingales.Proofs.S42.ExactSideObservation
public import GrowthFragmentationMartingales.Proofs.S42.RankedConvergenceInMean
public import GrowthFragmentationMartingales.Proofs.S42.EntranceCutLimit
public import GrowthFragmentationMartingales.Proofs.S42.EntranceCutLaw
public import GrowthFragmentationMartingales.Proofs.ExistsMarkedDriver
public import GrowthFragmentationMartingales.Proofs.S42.RankedPopulation

/-!
# Proof of `Corollary4_4`

The tilted population law equals that of the entrance population after
the first passage cut (`N28.map_tilted_population_eq_entranceCut`). The
summable cell lifetime bounds give right-continuous side-family ranks, so
dyadic ceilings recover the observations at the exact ages determined by
birth times (`N28.sideAgeObservation_eq_of_pointPath`).

For almost every entrance path, passage times tend to zero and the jumps
have locally finite power sum. Conditional on such a path, the expected
sum of absolute power differences tends to zero as the cut shrinks. The
ranked comparison gives convergence of bounded Lipschitz tests at finitely
many times (`N28.tendsto_integral_cutEve_test`). Independence of the
entrance path and the daughter drivers then permits dominated convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales

open N6 N17 N21 N28

/-- **Corollary 4.4** (`C8`). -/
theorem corollary4_4_proof : Corollary4_4 := by
  intro c c' ω α q hc hα hn hq hk hs Ω _ μ ξ ζ h P hP
    Ω₀ _ μ₀ Z ξ₀ ζ₀ hZ h₀ hi k s g hg hgb hLip
  classical
  let _ := hZ.1
  let _ := (h.isDriver []).isProbabilityMeasure
  obtain ⟨A, mA, ν, η, N, hη⟩ := existsMarkedDriver_proof c ω ω hc (Or.inl rfl)
  let _ := mA
  have hy := N13.isDriver_of_isMarkedDriver hc.2.2.2.1 hs hη
  have hnl := spineNonLattice_of_levy_Ioi_eq_zero hc hn
  obtain ⟨F, hF, hFe⟩ := exists_dloc_version hZ.2.1 hZ.2.2.1
  obtain ⟨C, hC⟩ := hgb
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  let D (v : Ω₀) := daughterDriverRows (drivingArray h₀ v)
  let R (p : ℕ → Ω) : DriverRows := fun j => drivingArray h (p j)
  have hD : Measurable D := measurable_daughterDriverRows.comp (measurable_drivingArray h₀)
  have hR : Measurable R := Measurable.of_eval fun j => (measurable_drivingArray h).comp (measurable_pi_apply j)
  have hDR : Q.map R = μ₀.map D := by
    change Q.map (fun p j => drivingArray h (p j)) = _
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => measurable_drivingArray h),
      N21.map_drivingArray_eq_of_isCellDriving h h₀]
    exact (map_daughterDriverRows h₀).symm
  let a (x : ℝ) (f : DLoc) := (upperPassage x f.1).toNNReal
  have ha (x : ℝ) : Measurable (a x) :=
    (measurable_upperPassage measurable_const DLoc.measurable_eval (fun f : DLoc => f.2)).ennreal_toNNReal
  let G (f : DLoc) (b : ℝ≥0) (r : DriverRows) := cutEveRankTest α s g (f, b, r)
  have hG := measurable_cutEveRankTest α s hg
  have hb (f : DLoc) (b : ℝ≥0) (r : DriverRows) : ‖G f b r‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact hC _
  have hinner (f : DLoc) (b : ℝ≥0) :
      (∫ v, G f b (R v) ∂Q) = ∫ v, G f b (D v) ∂μ₀ := by
    have hm : Measurable (G f b) := hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← integral_map hR.aemeasurable hm.aestronglyMeasurable, hDR,
      integral_map hD.aemeasurable hm.aestronglyMeasurable]
  let J (x : ℝ) (p : Ω₀ × Ω₀) := G (F p.1) (a x (F p.1)) (D p.2)
  let J₀ (p : Ω₀ × Ω₀) := G (F p.1) 0 (D p.2)
  have hJ (x : ℝ) : Measurable (J x) := hG.comp ((hF.comp measurable_fst).prodMk
    (((ha x).comp (hF.comp measurable_fst)).prodMk (hD.comp measurable_snd)))
  have hJ₀ : Measurable J₀ := hG.comp ((hF.comp measurable_fst).prodMk
    (measurable_const.prodMk (hD.comp measurable_snd)))
  have hPass := ae_tendsto_entrance_upperPassage_zero hc hs hα hy
    (hnl _ hs _ _ _ _ hy) (ae_signedJump_nonpos_of_shift hc hn hs hy) hZ
  have hJump : ∀ᵐ w ∂μ₀, ∀ i, jumpPowerSum (Z w) q (s i + 1 : ℝ≥0) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro i
    exact entranceJumpSummable_of_realization entranceRealizationSummable_proof
      c c' ω α hc hα hnl hs Ω₀ μ₀ Z hZ (s i + 1) q hq hk
  have hlim : Tendsto (fun x => ∫ w, ∫ v, J x (w,v) ∂μ₀ ∂μ₀) (𝓝[>] 0)
      (𝓝 (∫ w, ∫ v, J₀ (w,v) ∂μ₀ ∂μ₀)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Filter.Eventually.of_forall fun x => (hJ x).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => ae_of_all _ fun w => by
        simpa using (norm_integral_le_of_norm_le_const
          (μ := μ₀) (f := fun v => J x (w,v)) (ae_of_all _ fun v => hb _ _ _))
    · exact integrable_const _
    · filter_upwards [hPass, hJump, hFe] with w hw hwJ hew
      have hAw : Tendsto (fun x => a x (F w)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [a, hew] using hw
      have hCw (i : Fin k) : jumpPowerSum (F w).1 q (s i + 1 : ℝ≥0) ≠ ⊤ := hew ▸ hwJ i
      have hl := tendsto_integral_cutEve_test (α := α) hc hq hk h₀ (F w).2 s hCw hg ⟨C, hC⟩ hLip
      have he (b : ℝ≥0) (v : Ω₀) :
          G (F w) b (D v) = g (fun i => rankedAtom
            (cutEveSidePopulation (F w).1 (fun j z => pop α z (fun u => ξ₀ v (u ++ [j]))
              (fun u => ζ₀ v (u ++ [j]))) b (s i))) := rfl
      have he₀ (v : Ω₀) : J₀ (w,v) = g (fun i => rankedAtom (popE α (F w).1 (ξ₀ v) (ζ₀ v) (s i))) := by
        change G (F w) 0 (D v) = _
        simp only [he, cutEveSidePopulation_zero]
      simpa only [J, he, he₀, Function.comp_def] using hl.comp hAw
  let test (M : ℝ≥0 → Measure ℝ) := g (fun i => rankedAtom (M (s i)))
  have htest : Measurable test := hg.comp (Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_rankedAtom j).comp (measurable_pi_apply (s i)))
  have hLeft : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (∫ w, ∫ v, J x (w,v) ∂μ₀ ∂μ₀) =
        ∫ p, g (fun i => rankedAtom (pop α x (ξ p.1) (ζ p.1) (s i))) ∂P x := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    let V (p : Ω₀ × (ℕ → Ω)) := G (F p.1) (a x (F p.1)) (R p.2)
    have hV : Measurable V := hG.comp ((hF.comp measurable_fst).prodMk
      (((ha x).comp (hF.comp measurable_fst)).prodMk (hR.comp measurable_snd)))
    have hint : Integrable V (μ₀.prod Q) := Integrable.of_bound hV.aestronglyMeasurable C
      (ae_of_all _ fun p => hb _ _ _)
    have hM : Measurable (fun p : Ω × (ℕ → ℕ) => pop α x (ξ p.1) (ζ p.1)) := by
      exact (measurable_arrayPop α).comp
        (measurable_const.prodMk ((measurable_drivingArray h).comp measurable_fst))
    have hU : Measurable (fun p : Ω₀ × (ℕ → Ω) => fun t =>
          cutEveSidePopulation (F p.1).1 (fun j z d => pop α z (ξ (p.2 j)) (ζ (p.2 j)) d)
            (a x (F p.1)) t) := by
      exact (measurable_cutEveSidePopulation α).comp
        ((hF.comp measurable_fst).prodMk (((ha x).comp (hF.comp measurable_fst)).prodMk
          (hR.comp measurable_snd)))
    have hmap := map_tilted_population_eq_entranceCut hc hn hs hα hx h (hP x hx) hη hZ hF hFe
    calc
      _ = ∫ w, ∫ v, V (w,v) ∂Q ∂μ₀ := by
        apply integral_congr_ae
        exact ae_of_all _ fun w => (hinner (F w) (a x (F w))).symm
      _ = ∫ p, V p ∂(μ₀.prod Q) := (integral_prod V hint).symm
      _ = _ := by
        rw [← integral_map hM.aemeasurable htest.aestronglyMeasurable, hmap,
          integral_map hU.aemeasurable htest.aestronglyMeasurable]
        rfl
  have hRight :
      (∫ w, ∫ v, J₀ (w,v) ∂μ₀ ∂μ₀) =
        ∫ w, g (fun i => rankedAtom (popE α (Z w) (ξ₀ w) (ζ₀ w) (s i))) ∂μ₀ := by
    have hint : Integrable J₀ (μ₀.prod μ₀) := Integrable.of_bound hJ₀.aestronglyMeasurable C
      (ae_of_all _ fun p => hb _ _ _)
    let L (p : DLoc × DriverRows) := G p.1 0 p.2
    have hL : Measurable L := hG.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hind := (indepFun_dloc_drivingArray h₀ hi hFe).comp measurable_id measurable_daughterDriverRows
    have hmap : μ₀.map (fun w => (F w, D w)) = (μ₀.map F).prod (μ₀.map D) :=
      hind.map_prod_eq_prod_map_map hF.aemeasurable hD.aemeasurable
    calc
      _ = ∫ p, J₀ p ∂(μ₀.prod μ₀) := (integral_prod J₀ hint).symm
      _ = ∫ p, L p ∂(Measure.map (Prod.map F D) (μ₀.prod μ₀)) :=
        (integral_map (μ := μ₀.prod μ₀)
          ((hF.comp measurable_fst).prodMk (hD.comp measurable_snd)).aemeasurable
          (f := L) hL.aestronglyMeasurable).symm
      _ = ∫ w, L (F w, D w) ∂μ₀ := by
        rw [← Measure.map_prod_map _ _ hF hD, ← hmap]
        exact integral_map (hF.prodMk hD).aemeasurable hL.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hFe] with w hw
        change g (fun i => rankedAtom (cutEveSidePopulation (F w).1
          (fun j z => pop α z (fun u => ξ₀ w (u ++ [j])) (fun u => ζ₀ w (u ++ [j]))) 0 (s i))) = _
        simp only [cutEveSidePopulation_zero, hw]
  exact (hlim.congr' hLeft).trans_eq (congrArg nhds hRight)

end GrowthFragmentationMartingales
