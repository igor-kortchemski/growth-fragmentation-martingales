/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutBranching

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N6

/-- Integrate all daughter rows after transporting the old rows to their
restarted law. This test still observes the full past. -/
@[expose] noncomputable def cutRowsIntegral (α : ℝ) (t : ℝ≥0) (n : ℕ) (ν : Measure DrivingArray)
    (H : CutObservation t → ℝ≥0∞) (g : Path) (r : Iic t → ℝ) (e : KilledDriver) : ℝ≥0∞ :=
  ∫⁻ Dnew, ∫⁻ Dold,
    H (branchRowsAtCut α t n g r (cutRootFuture α n (r ⟨t, le_rfl⟩) e Dnew) Dold)
    ∂Measure.infinitePi (fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν))
    ∂Measure.infinitePi (fun _ : ℕ => ν)

theorem measurable_cutRowsIntegral {A : Type*} [MeasurableSpace A] {α : ℝ} {t : ℝ≥0}
    {n : ℕ} (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    {H : CutObservation t → ℝ≥0∞} (hH : Measurable H)
    {g : A → Path} {r : A → Iic t → ℝ} {e : A → KilledDriver}
    (hb : ∀ j, Measurable (fun a => negJumpTime (g a) j))
    (hz : ∀ j, Measurable (fun a => negJumpSize (g a) j))
    (hr : Measurable r) (he : Measurable e) :
    Measurable (fun a => cutRowsIntegral α t n ν H (g a) (r a) (e a)) := by
  let B := A × (ℕ → DrivingArray)
  let C := B × (ℕ → DrivingArray × (Ulam → DrivingArray))
  have hC : Measurable (fun p : C => cutRootFuture α n (r p.1.1 ⟨t, le_rfl⟩) (e p.1.1) p.1.2) :=
    measurable_cutRootFuture ((hr.eval (a := ⟨t, le_rfl⟩)).comp measurable_fst.fst)
      (he.comp measurable_fst.fst) (fun j => (measurable_pi_apply j).comp measurable_fst.snd) α n
  exact (hH.comp (measurable_branchRowsAtCut
    (fun j => (hb j).comp measurable_fst.fst) (fun j => (hz j).comp measurable_fst.fst)
    (hr.comp measurable_fst.fst) hC (fun j => (measurable_pi_apply j).comp measurable_snd)
    )).lintegral_prod_right'.lintegral_prod_right'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

set_option maxHeartbeats 450000 in
theorem lintegral_cutRowsIntegral_restart (hξ : IsCellDriving c ξ ζ μ) {α x : ℝ}
    (hx : 0 < x) (t : ℝ≥0) (n : ℕ) (H : CutObservation t → ℝ≥0∞) (hH : Measurable H) :
    let R (w : Ω) := drivingArray hξ w []
    let ν := μ.map (drivingArray hξ)
    let Q := μ.map R
    let J (d e : KilledDriver) := cutRowsIntegral α t n ν H (cutPrefix (α := α) hx t d)
      (fun s => motherPath α x d s) e
    (∫⁻ d, J d (motherRestartDriver α x t d) ∂Q) = ∫⁻ d, ∫⁻ e, J d e ∂Q ∂Q := by
  classical
  let := (hξ.isDriver []).isProbabilityMeasure
  let A := drivingArray hξ
  let R (w : Ω) := A w []
  let ν := μ.map A
  let Q := μ.map R
  let J (d e : KilledDriver) := cutRowsIntegral α t n ν H (cutPrefix (α := α) hx t d)
    (fun s => motherPath α x d s) e
  have hA : Measurable A := measurable_drivingArray hξ
  have hR : Measurable R := hA.eval (a := [])
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hY : Measurable (fun d (s : Iic t) => motherPath α x d s) :=
    Measurable.of_eval fun s => measurable_motherEval α x s
  have hJ : Measurable (fun p : KilledDriver × KilledDriver => J p.1 p.2) :=
    measurable_cutRowsIntegral ν hH
      (fun j => (measurable_cutPrefix_ranks hx t j).1.comp measurable_fst)
      (fun j => (measurable_cutPrefix_ranks hx t j).2.comp measurable_fst)
      (hY.comp measurable_fst) measurable_snd
  let F (p : ((Iic t → ℝ) × DLoc) × KilledDriver) :=
    cutRowsIntegral α t n ν H p.1.2.1 p.1.1 p.2
  have hF : Measurable F := measurable_cutRowsIntegral ν hH
    (fun j => (measurable_rankedNegJump_dloc j).1.comp measurable_fst.snd)
    (fun j => (measurable_rankedNegJump_dloc j).2.comp measurable_fst.snd)
    measurable_fst.fst measurable_snd
  let E := {w : Ω | 0 < motherPath α x (R w) t}
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((measurable_motherEval α x t).comp hR)
  have he (w : Ω) (hw : w ∈ E) (e : KilledDriver) :
      J (R w) e = F ((fun s : Iic t => motherPath α x (R w) s, stoppedMother (α := α) hx t (R w)), e) := by
    change 0 < motherPath α x (R w) t at hw
    simp only [J, F, cutPrefix, ite_eq_left hw]
  have hpair : Measurable (fun d : KilledDriver => (d, motherRestartDriver α x t d)) :=
    measurable_id.prodMk (measurable_motherRestartDriver α x t)
  have hT := hJ.comp hpair
  change (∫⁻ d, J d (motherRestartDriver α x t d) ∂(μ.map R)) =
    ∫⁻ d, ∫⁻ e, J d e ∂Q ∂(μ.map R)
  calc
    _ = ∫⁻ w, J (R w) (motherRestartDriver α x t (R w)) ∂μ :=
      lintegral_map (μ := μ) (g := R) hT hR
    _ = ∫⁻ w, ∫⁻ e, J (R w) e ∂Q ∂μ := by
      rw [← Measure.restrict_add_restrict_compl (μ := μ) hE, lintegral_add_measure, lintegral_add_measure]
      congr 1
      · rw [setLIntegral_congr_fun hE (fun w hw => he w hw (motherRestartDriver α x t (R w)))]
        refine (lintegral_motherRestartDriver_with_prefix (hξ.isDriver []) (α := α) hx t F hF).trans ?_
        apply setLIntegral_congr_fun hE
        intro w hw
        exact lintegral_congr fun e => (he w hw e).symm
      · apply setLIntegral_congr_fun hE.compl
        intro w hw
        have hlive : ¬ 0 < motherPath α x (R w) t := hw
        simp only [J, cutRowsIntegral, cutRootFuture, ite_eq_right hlive, lintegral_const,
          measure_univ, mul_one]
    _ = _ := (lintegral_map (μ := μ) (g := R) (hJ.lintegral_prod_right' (ν := Q)) hR).symm

/-- Integrating a fresh root driver and its new daughter rows is equivalent
to drawing a single fresh array for the root continuation. -/
theorem lintegral_cutRowsIntegral_fresh (hξ : IsCellDriving c ξ ζ μ) {α : ℝ}
    (t : ℝ≥0) (n : ℕ) (H : CutObservation t → ℝ≥0∞) (hH : Measurable H)
    (g : Path) (r : Iic t → ℝ) :
    let ν := μ.map (drivingArray hξ)
    let Q := μ.map (fun w => drivingArray hξ w [])
    (∫⁻ e, cutRowsIntegral α t n ν H g r e ∂Q) =
      ∫⁻ U, ∫⁻ Dold, H (branchRowsAtCut α t n g r (freshCutRoot α n (r ⟨t, le_rfl⟩) U) Dold)
        ∂Measure.infinitePi (fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν)) ∂ν := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let A := drivingArray hξ
  let ν := μ.map A
  let Q := μ.map (fun w => A w [])
  let N := Measure.infinitePi fun _ : ℕ => ν
  let M := Measure.infinitePi fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν)
  let F (p : KilledDriver × (ℕ → DrivingArray)) :=
    ∫⁻ Dold, H (branchRowsAtCut α t n g r
      (cutRootFuture α n (r ⟨t, le_rfl⟩) p.1 p.2) Dold) ∂M
  let W (w : Ω) := (A w [], fun j u => A w (u ++ [j]))
  have hA : Measurable A := measurable_drivingArray hξ
  have hW : Measurable W := (hA.eval (a := [])).prodMk (Measurable.of_eval fun j =>
    Measurable.of_eval fun u => hA.eval (a := u ++ [j]))
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hF : Measurable F :=
    (hH.comp (measurable_branchRowsAtCut (fun _ => measurable_const) (fun _ => measurable_const)
      measurable_const (measurable_cutRootFuture measurable_const measurable_fst.fst
        (fun j => (measurable_pi_apply j).comp measurable_fst.snd) α n)
      (fun j => (measurable_pi_apply j).comp measurable_snd))).lintegral_prod_right'
  have hFr : Measurable (fun U : DrivingArray => ∫⁻ Dold, H (branchRowsAtCut α t n g r
      (freshCutRoot α n (r ⟨t, le_rfl⟩) U) Dold) ∂M) :=
    (hH.comp (measurable_branchRowsAtCut (fun _ => measurable_const) (fun _ => measurable_const)
      measurable_const (measurable_freshCutRoot measurable_const measurable_fst α n)
      (fun j => (measurable_pi_apply j).comp measurable_snd))).lintegral_prod_right'
  have hWlaw : μ.map W = Q.prod N := map_root_daughterArrays hξ
  change (∫⁻ e, ∫⁻ Dnew, F (e, Dnew) ∂N ∂Q) = _
  rw [← lintegral_prod _ hF.aemeasurable, ← hWlaw, lintegral_map hF hW, lintegral_map hFr hA]
  rfl

private theorem ae_motherJumpPower (hξ : IsCellDriving c ξ ζ μ) {q α x : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    ∀ᵐ d ∂(μ.map (fun w => drivingArray hξ w [])), jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤ := by
  have hm : Measurable (fun d => jumpPowerSum (motherPath α x d) q ⊤) := by
    have he (d : KilledDriver) : jumpPowerSum (motherPath α x d) q ⊤ =
        ENNReal.ofReal (x ^ q) * N5.driverJumpPowerSum q d.1.1 d.2 ⊤ :=
      N5.jumpPowerSum_top_eq_driver d.1.2 hx q
    simp only [he]
    exact measurable_const.mul ((N5.measurable_driverJumpPowerSum q ⊤).comp measurable_swap)
  have hs : MeasurableSet {d | jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤} :=
    (measurableSet_eq_fun hm measurable_const).compl
  apply (ae_map_iff ((measurable_drivingArray hξ).eval (a := [])).aemeasurable hs).2
  filter_upwards [ae_cell_jumpPowerSum_ne_top hξ hq hneg α x] with w hw
  exact hw []

/-- Integrate the actual successor-cutoff observation after transporting
the old daughters' joint laws. -/
theorem lintegral_actual_successor (hξ : IsCellDriving c ξ ζ μ) {q α x : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (t : ℝ≥0) (n : ℕ) (ih : ∀ z > 0, ∀ b, GenerationBranchingLaw α z ξ ζ μ b n)
    (H : CutObservation t → ℝ≥0∞) (hH : Measurable H) :
    let ν := μ.map (drivingArray hξ)
    let Q := μ.map (fun w => drivingArray hξ w [])
    (∫⁻ w, H (enrichedPast α x ξ ζ t w, truncateGenerations (n + 1)
      (fun s => enrichedPop α x (ξ w) (ζ w) (t + s))) ∂μ) =
      ∫⁻ d, ∫⁻ U, ∫⁻ D, H (branchRowsAtCut α t n (cutPrefix (α := α) hx t d)
        (fun s => motherPath α x d s) (freshCutRoot α n (motherPath α x d t) U) D)
        ∂Measure.infinitePi (fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν)) ∂ν ∂Q := by
  classical
  let := (hξ.isDriver []).isProbabilityMeasure
  let A := drivingArray hξ
  let R (w : Ω) := A w []
  let ν := μ.map A
  let Q := μ.map R
  let N := Measure.infinitePi fun _ : ℕ => ν
  let W (w : Ω) := (R w, fun (j : ℕ) (u : Ulam) => A w (u ++ [j]))
  let F (p : KilledDriver × (ℕ → DrivingArray)) (s : ℝ≥0) :=
    let f := motherPath α x p.1
    assemblePopulation α (negJumpTime f) (negJumpSize f) p.2 (f s) s
  let K (p : KilledDriver × (ℕ → DrivingArray)) :=
    H ((fun s : Iic t => F p s), truncateGenerations (n + 1) (fun s => F p (t + s)))
  have hA := measurable_drivingArray hξ
  have hR : Measurable R := hA.eval (a := [])
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hW : Measurable W := hR.prodMk (Measurable.of_eval fun j =>
    Measurable.of_eval fun u => hA.eval (a := u ++ [j]))
  have hF (s : ℝ≥0) : Measurable (fun p => F p s) := by
    have hm (j : ℕ) := measurable_ranked_cellProcess (x := fun (_ : KilledDriver) => x)
      measurable_const measurable_fst measurable_snd α j
    exact measurable_assemblePopulation (fun j => (hm j).1.comp measurable_fst)
      (fun j => (hm j).2.comp measurable_fst) (fun j => (measurable_pi_apply j).comp measurable_snd)
      ((measurable_motherEval α x s).comp measurable_fst) measurable_const α
  have hK : Measurable K := hH.comp ((Measurable.of_eval fun s : Iic t => hF (s : ℝ≥0)).prodMk
    ((measurable_truncateGenerations (n + 1)).comp (Measurable.of_eval fun s => hF (t + s))))
  have hWlaw : μ.map W = Q.prod N := map_root_daughterArrays hξ
  change _ = ∫⁻ d, ∫⁻ U, ∫⁻ D, H (branchRowsAtCut α t n (cutPrefix (α := α) hx t d)
    (fun s => motherPath α x d s) (freshCutRoot α n (motherPath α x d t) U) D) ∂_ ∂ν ∂Q
  calc
    _ = ∫⁻ w, K (W w) ∂μ := by
      apply lintegral_congr
      intro w
      apply congrArg H
      exact Prod.ext (funext fun s => enrichedPop_eq_assemblePopulation α x (A w) s)
        (congrArg (truncateGenerations (n + 1))
          (funext fun s => enrichedPop_eq_assemblePopulation α x (A w) (t + s)))
    _ = ∫⁻ d, ∫⁻ D, K (d, D) ∂N ∂Q := by
      rw [← lintegral_map hK hW, hWlaw, lintegral_prod _ hK.aemeasurable]
    _ = ∫⁻ d, cutRowsIntegral α t n ν H (cutPrefix (α := α) hx t d)
        (fun s => motherPath α x d s) (motherRestartDriver α x t d) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [ae_motherJumpPower hξ hx hq hneg (α := α)] with d hd
      rw [lintegral_actualCutRows hx hq.1 t d hd ν n H hH]
      apply lintegral_congr
      intro Dnew
      exact lintegral_cutRows_daughters hξ ih _ _ _ H hH
    _ = ∫⁻ d, ∫⁻ e, cutRowsIntegral α t n ν H (cutPrefix (α := α) hx t d)
        (fun s => motherPath α x d s) e ∂Q ∂Q :=
      lintegral_cutRowsIntegral_restart hξ hx t n H hH
    _ = _ := lintegral_congr fun d =>
      lintegral_cutRowsIntegral_fresh hξ t n H hH _ _

set_option maxHeartbeats 450000 in
/-- Integrate the independent restarted forest by grouping its copies and
the original drivers into daughter-subtree rows. -/
theorem lintegral_branching_successor [IsProbabilityMeasure μ]
    (hξ : IsCellDriving c ξ ζ μ) {q α x : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (t : ℝ≥0) (n : ℕ) (H : CutObservation t → ℝ≥0∞) (hH : Measurable H) :
    let ν := μ.map (drivingArray hξ)
    let Q := μ.map (fun w => drivingArray hξ w [])
    (∫⁻ p, H (enrichedPast α x ξ ζ t p.1, truncateGenerations (n + 1)
      (branchingPopulation α x ξ ζ t p)) ∂μ.prod (Measure.infinitePi fun _ : Ulam => μ)) =
      ∫⁻ d, ∫⁻ U, ∫⁻ D, H (branchRowsAtCut α t n (cutPrefix (α := α) hx t d)
        (fun s => motherPath α x d s) (freshCutRoot α n (motherPath α x d t) U) D)
        ∂Measure.infinitePi (fun _ : ℕ => ν.prod (Measure.infinitePi fun _ : Ulam => ν)) ∂ν ∂Q := by
  classical
  let A := drivingArray hξ
  let R (w : Ω) := A w []
  let ν := μ.map A
  let Q := μ.map R
  let Λ := Measure.infinitePi fun _ : Ulam => ν
  let N := Measure.infinitePi fun _ : ℕ => ν
  let M := Measure.infinitePi fun _ : ℕ => Λ
  let L := Measure.infinitePi fun _ : Ulam => μ
  let W (w : Ω) := (R w, fun (j : ℕ) (u : Ulam) => A w (u ++ [j]))
  let V (w : Ulam → Ω) := (A (w []), fun (j : ℕ) (u : Ulam) => A (w (u ++ [j])))
  let F (d : KilledDriver) (U : DrivingArray) (D : ℕ → DrivingArray × (Ulam → DrivingArray)) :=
    H (branchRowsAtCut α t n (motherPath α x d) (fun s => motherPath α x d s)
      (freshCutRoot α n (motherPath α x d t) U) D)
  let K (p : (KilledDriver × (ℕ → DrivingArray)) × (DrivingArray × (ℕ → Ulam → DrivingArray))) :=
    F p.1.1 p.2.1 (fun j => (p.1.2 j, p.2.2 j))
  have hA := measurable_drivingArray hξ
  have hR : Measurable R := hA.eval (a := [])
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hW : Measurable W := hR.prodMk (Measurable.of_eval fun j =>
    Measurable.of_eval fun u => hA.eval (a := u ++ [j]))
  have hV : Measurable V := (hA.comp (measurable_pi_apply [])).prodMk (Measurable.of_eval fun j =>
    Measurable.of_eval fun u => hA.comp (measurable_pi_apply (u ++ [j])))
  have hm (j : ℕ) := measurable_ranked_cellProcess (x := fun (_ : KilledDriver) => x)
    measurable_const measurable_fst measurable_snd α j
  have hF : Measurable (fun p : KilledDriver × DrivingArray × (ℕ → DrivingArray × (Ulam → DrivingArray)) =>
      F p.1 p.2.1 p.2.2) := hH.comp (measurable_branchRowsAtCut
    (fun j => (hm j).1.comp measurable_fst) (fun j => (hm j).2.comp measurable_fst)
    (Measurable.of_eval fun s => (measurable_motherEval α x s).comp measurable_fst)
    (measurable_freshCutRoot ((measurable_motherEval α x t).comp measurable_fst) measurable_snd.fst α n)
    (fun j => (measurable_pi_apply j).comp measurable_snd.snd))
  have hzip : Measurable (fun p : (KilledDriver × (ℕ → DrivingArray)) ×
      (DrivingArray × (ℕ → Ulam → DrivingArray)) =>
      (p.1.1, p.2.1, fun j : ℕ => (p.1.2 j, p.2.2 j))) :=
    measurable_fst.fst.prodMk (measurable_snd.fst.prodMk
      (Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst.snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd)))
  have hK := hF.comp hzip
  have hWV : (μ.prod L).map (Prod.map W V) = (Q.prod N).prod (ν.prod M) := by
    rw [← Measure.map_prod_map _ _ hW hV]
    exact congrArg₂ Measure.prod (map_root_daughterArrays hξ) (map_fresh_root_daughterRows hξ)
  change _ = ∫⁻ d, ∫⁻ U, ∫⁻ D, H (branchRowsAtCut α t n (cutPrefix (α := α) hx t d)
    (fun s => motherPath α x d s) (freshCutRoot α n (motherPath α x d t) U) D) ∂_ ∂ν ∂Q
  calc
    _ = ∫⁻ p : Ω × (Ulam → Ω), K (Prod.map W V p) ∂μ.prod L := by
      apply lintegral_congr_ae
      have hfin : ∀ᵐ p ∂μ.prod L, jumpPowerSum (motherPath α x (R p.1)) q ⊤ ≠ ⊤ :=
        Measure.quasiMeasurePreserving_fst.ae
          ((ae_cell_jumpPowerSum_ne_top hξ hq hneg α x).mono (fun _ h => h []))
      filter_upwards [hfin] with p hp
      apply congrArg H
      have he := branchingPopulationFrom_cutRows hx hq.1 t (A p.1) (fun u => A (p.2 u)) hp n
      have he' := branchRowsAtCut_reindex hx hq.1 t (R p.1) hp n
        (fun s => motherPath α x (R p.1) s) (freshCutRoot α n (motherPath α x (R p.1) t) (A (p.2 [])))
        (fun j => ((W p.1).2 j, (V p.2).2 j))
      exact he.trans he'.symm
    _ = ∫⁻ p, K p ∂(Q.prod N).prod (ν.prod M) := by
      calc
        _ = ∫⁻ p, K p ∂(μ.prod L).map (Prod.map W V) :=
          (lintegral_map (μ := μ.prod L) hK (hW.prodMap hV)).symm
        _ = _ := by rw [hWV]
    _ = ∫⁻ d, ∫⁻ U, ∫⁻ D, F d U D ∂Measure.infinitePi (fun _ : ℕ => ν.prod Λ) ∂ν ∂Q :=
      lintegral_pair_daughterRows Q ν ν Λ F hF
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_motherJumpPower hξ hx hq hneg (α := α)] with d hd
      apply lintegral_congr
      intro U
      refine (lintegral_congr fun D => congrArg H
        (branchRowsAtCut_reindex hx hq.1 t d hd n _ _ D)).trans ?_
      exact lintegral_reindex_rows (ν.prod Λ) (cutPrefixRank (α := α) hx t d)
        {j | negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)}
        (cutPrefixRank_injOn hx hq.1 t d hd) _
        (hH.comp (measurable_branchRowsAtCut (fun _ => measurable_const) (fun _ => measurable_const)
          measurable_const measurable_const (fun j => measurable_pi_apply j)))
        (by
          intro D D' he
          apply congrArg H
          apply Prod.ext <;> funext s <;> simp only [branchRowsAtCut, joinCutRows] <;> congr 1 <;>
            apply Measure.sum_congr <;> intro j <;>
            by_cases hj : negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)
          all_goals first
          | rw [ite_eq_left hj, ite_eq_left hj, he hj]
          | rw [ite_eq_right hj, ite_eq_right hj])


end GrowthFragmentationMartingales.N6
