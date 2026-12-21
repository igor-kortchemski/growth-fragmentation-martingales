/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.CellSubcritical
public import GrowthFragmentationMartingales.Proofs.Area.FiniteCut

/-!
# The population at a subcritical power

For `q ≥ 0` with `κ(q) ≤ 0`, `E_x[F_q(𝐗(t))] ≤ x^q` (`lintegral_popSum_le_sub`). The living mass
of the generations below `n` satisfies a recursion over the daughters of the Eve cell
(`liveTrunc`, `liveTrunc_eq_liveCutMass`); its mean is bounded by induction on `n`, using the
independence of the Eve driver and the daughter subtrees and the single-cell inequality
`lintegral_live_add_past_le`. Fatou's lemma concludes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N20 N26

/-- The cell of the subtree of the daughter `[j]` at time `t`. -/
theorem cellAt_daughter (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (j : ℕ) (u : Ulam)
    (t : ℝ≥0) :
    cellAt α x y l (u ++ [j]) t =
      if birthTime α x y l [j] ≤ t then
        cellAt α (initialSize α x y l [j]) (fun w => y (w ++ [j])) (fun w => l (w ++ [j])) u
          (t - (birthTime α x y l [j]).toNNReal)
      else 0 := by
  classical
  split_ifs with hb
  · have hfin : birthTime α x y l [j] ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hle : (birthTime α x y l [j]).toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
      exact hb
    rw [← cellAt_subtree α x y l [j] u hfin, add_tsub_cancel_of_le hle]
  · have hb' : ¬ birthTime α x y l (u ++ [j]) ≤ t := by
      rw [birthTime_subtree]
      exact fun h => hb (le_self_add.trans h)
    simp [cellAt, hb']

open Classical in
/-- The living power mass of the generations below `n` at time `t`, on a driving array. -/
noncomputable def liveTrunc (α q : ℝ) : ℕ → ℝ → ℝ≥0 → DrivingArray → ℝ≥0∞
  | 0, _, _, _ => 0
  | n + 1, x, t, D =>
    birthWeight q (motherPath α x (D []) t) +
      ∑' j, if negJumpTime (motherPath α x (D [])) j ≤ (t : ℝ≥0∞) then
        liveTrunc α q n (negJumpSize (motherPath α x (D [])) j)
          (t - (negJumpTime (motherPath α x (D [])) j).toNNReal) (fun u => D (u ++ [j]))
      else 0

theorem measurable_liveTrunc (α q : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ≥0 × DrivingArray => liveTrunc α q n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hD : Measurable (fun p : ℝ × ℝ≥0 × DrivingArray => p.2.2 []) :=
      (measurable_pi_apply []).comp measurable_snd.snd
    have hX : Measurable (fun p : ℝ × ℝ≥0 × DrivingArray => motherPath α p.1 (p.2.2 []) p.2.1) :=
      measurable_cellProcess_eval measurable_fst hD.fst hD.snd measurable_snd.fst α
    refine ((measurable_birthWeight q).comp hX).add (Measurable.tsum fun j => ?_)
    have hr := measurable_ranked_cellProcess measurable_fst hD.fst hD.snd α j
    have hsub : Measurable (fun p : ℝ × ℝ≥0 × DrivingArray => fun u => p.2.2 (u ++ [j])) :=
      measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp measurable_snd.snd
    exact (ih.comp (hr.2.prodMk ((measurable_snd.fst.sub hr.1.ennreal_toNNReal).prodMk hsub))).ite
      (measurableSet_le hr.1 (measurable_coe_nnreal_ennreal.comp measurable_snd.fst))
      measurable_const

theorem measurable_liveTrunc_at (α q : ℝ) (n : ℕ) (x : ℝ) (t : ℝ≥0) :
    Measurable (fun D : DrivingArray => liveTrunc α q n x t D) :=
  (measurable_liveTrunc α q n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem liveTrunc_eq_liveCutMass (α q : ℝ) (n : ℕ) (x : ℝ) (t : ℝ≥0) (D : DrivingArray) :
    liveTrunc α q n x t D = liveCutMass α x q (fun u => (D u).1.1) (fun u => (D u).2) t n := by
  induction n generalizing x t D with
  | zero => simp [liveTrunc, liveCutMass]
  | succ n ih =>
    rw [liveCutMass, tsum_root_add_rows]
    simp only [liveTrunc]
    congr 1
    · simp [cellAt, birthTime, cell, motherPath]
    · apply tsum_congr
      intro j
      have hbj : birthTime α x (fun u => (D u).1.1) (fun u => (D u).2) [j] =
          negJumpTime (motherPath α x (D [])) j := by
        rw [birthTime, birthTime, zero_add]
        rfl
      simp only [List.length_append, List.length_singleton, Nat.add_lt_add_iff_right,
        cellAt_daughter, hbj]
      by_cases hb : negJumpTime (motherPath α x (D [])) j ≤ (t : ℝ≥0∞)
      · simp only [hb, ite_true]
        rw [ih]
        rfl
      · simp [hb, birthWeight]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Integrating a sum over the daughters of the Eve cell of a test of the Eve driver and of the
driving array of the daughter's subtree: the subtrees can be replaced by independent copies. -/
theorem lintegral_root_daughters (h : IsCellDriving c ξ ζ μ)
    (G : KilledDriver → ℕ → DrivingArray → ℝ≥0∞)
    (hG : ∀ j, Measurable (fun p : KilledDriver × DrivingArray => G p.1 j p.2)) :
    (∫⁻ w, ∑' j, G (drivingArray h w []) j (fun u => drivingArray h w (u ++ [j])) ∂μ) =
      ∫⁻ w, ∑' j, ∫⁻ D, G (drivingArray h w []) j D ∂(μ.map (drivingArray h)) ∂μ := by
  have := (h.isDriver []).isProbabilityMeasure
  have hD := measurable_drivingArray h
  have hν : IsProbabilityMeasure (μ.map (drivingArray h)) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hR : IsProbabilityMeasure (μ.map (fun w => drivingArray h w [])) :=
    (Measure.isProbabilityMeasure_map_iff (hD.eval (a := [])).aemeasurable).mpr inferInstance
  let f (z : KilledDriver × (ℕ → DrivingArray)) := ∑' j, G z.1 j (z.2 j)
  have hf : Measurable f := Measurable.tsum fun j =>
    (hG j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hg : Measurable (fun w => (drivingArray h w [], fun j u => drivingArray h w (u ++ [j]))) :=
    hD.eval.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hD.eval (a := u ++ [j]))
  let k (r : KilledDriver) := ∑' j, ∫⁻ D, G r j D ∂(μ.map (drivingArray h))
  have hk : Measurable k := Measurable.tsum fun j => (hG j).lintegral_prod_right'
  calc
    _ = ∫⁻ z, f z ∂((μ.map (fun w => drivingArray h w [])).prod
          (Measure.infinitePi fun _ : ℕ => μ.map (drivingArray h))) := by
      rw [← map_root_daughterArrays h]
      exact (lintegral_map hf hg).symm
    _ = ∫⁻ r, k r ∂(μ.map (fun w => drivingArray h w [])) := by
      rw [lintegral_prod _ hf.aemeasurable]
      refine lintegral_congr fun r => ?_
      change (∫⁻ z, ∑' j, G r j (z j) ∂(Measure.infinitePi fun _ : ℕ => μ.map (drivingArray h))) = _
      rw [lintegral_tsum (f := fun j (z : ℕ → DrivingArray) => G r j (z j)) (fun j =>
        ((hG j).comp (measurable_const.prodMk (measurable_pi_apply j))).aemeasurable)]
      refine tsum_congr fun j => ?_
      calc
        _ = ∫⁻ D, G r j D ∂((Measure.infinitePi fun _ : ℕ => μ.map (drivingArray h)).map
              (fun z => z j)) :=
          (lintegral_map ((hG j).comp (measurable_const.prodMk measurable_id))
            (measurable_pi_apply j)).symm
        _ = _ := by rw [Measure.infinitePi_map_eval]
    _ = _ := lintegral_map hk (hD.eval (a := []))

/-- The mean living mass of the generations below `n` is at most the initial power. -/
theorem lintegral_liveTrunc_le (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (n : ℕ) (x : ℝ) (t : ℝ≥0) :
    (∫⁻ D, liveTrunc α q n x t D ∂(μ.map (drivingArray h))) ≤ birthWeight q x := by
  classical
  have hD := measurable_drivingArray h
  induction n generalizing x t with
  | zero => simp [liveTrunc]
  | succ n ih =>
    rw [lintegral_map (measurable_liveTrunc_at α q (n + 1) x t) hD]
    by_cases hx : 0 < x
    swap
    · have hz : ∀ D : DrivingArray, liveTrunc α q (n + 1) x t D = 0 := by
        intro D
        have hm : motherPath α x (D []) = fun _ => 0 := by
          funext s
          simp [motherPath, cellProcess, hx]
        have hnj : ∀ j, negJumpTime (motherPath α x (D [])) j = ⊤ := by
          intro j
          rw [hm]
          simp [negJumpTime, IsRankedNegJump, negJump]
        have hb : birthWeight q (motherPath α x (D []) t) = 0 := by
          rw [hm]
          simp [birthWeight]
        simp [liveTrunc, hnj, hb]
      simp [hz]
    let G (r : KilledDriver) (j : ℕ) (D' : DrivingArray) : ℝ≥0∞ :=
      if negJumpTime (motherPath α x r) j ≤ (t : ℝ≥0∞) then
        liveTrunc α q n (negJumpSize (motherPath α x r) j)
          (t - (negJumpTime (motherPath α x r) j).toNNReal) D'
      else 0
    have hG : ∀ j, Measurable (fun p : KilledDriver × DrivingArray => G p.1 j p.2) := by
      intro j
      have hr := measurable_ranked_cellProcess (x := fun _ : KilledDriver × DrivingArray => x)
        measurable_const measurable_fst.fst measurable_fst.snd α j
      exact ((measurable_liveTrunc α q n).comp (hr.2.prodMk
        ((measurable_const.sub hr.1.ennreal_toNNReal).prodMk measurable_snd))).ite
        (measurableSet_le hr.1 measurable_const) measurable_const
    have hA : Measurable (fun w => birthWeight q (motherPath α x (drivingArray h w []) t)) :=
      (measurable_birthWeight q).comp ((measurable_motherEval α x t).comp (hD.eval (a := [])))
    calc
      (∫⁻ w, liveTrunc α q (n + 1) x t (drivingArray h w) ∂μ) =
          ∫⁻ w, birthWeight q (motherPath α x (drivingArray h w []) t) +
            ∑' j, G (drivingArray h w []) j (fun u => drivingArray h w (u ++ [j])) ∂μ := by
        simp only [liveTrunc]
        rfl
      _ = (∫⁻ w, birthWeight q (motherPath α x (drivingArray h w []) t) ∂μ) +
            ∫⁻ w, ∑' j, ∫⁻ D, G (drivingArray h w []) j D ∂(μ.map (drivingArray h)) ∂μ := by
        rw [lintegral_add_left hA, lintegral_root_daughters h G hG]
      _ ≤ (∫⁻ w, birthWeight q (motherPath α x (drivingArray h w []) t) ∂μ) +
            ∫⁻ w, pastDaughterMass α x q t (drivingArray h w []) ∂μ := by
        gcongr with w
        unfold pastDaughterMass
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hb : negJumpTime (motherPath α x (drivingArray h w [])) j ≤ (t : ℝ≥0∞)
        · simp only [G, hb, ite_true]
          exact ih _ _
        · simp [G, hb]
      _ = ∫⁻ w, birthWeight q (motherPath α x (drivingArray h w []) t) +
            pastDaughterMass α x q t (drivingArray h w []) ∂μ := (lintegral_add_left hA _).symm
      _ ≤ ENNReal.ofReal (x ^ q) := lintegral_live_add_past_le (h.isDriver []) hq hk hneg hx t
      _ = birthWeight q x := by simp [birthWeight, hx]

/-- **Subcritical population bound.** For `q ≥ 0` with `κ(q) ≤ 0`,
`E_x[F_q(𝐗(t))] ≤ x^q` (`0` if `x ≤ 0`). -/
theorem lintegral_popSum_le_sub (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (x : ℝ) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ) ≤ birthWeight q x := by
  have hD := measurable_drivingArray h
  let f (n : ℕ) (w : Ω) := liveTrunc α q n x t (drivingArray h w)
  have hf (n : ℕ) : Measurable (f n) := (measurable_liveTrunc_at α q n x t).comp hD
  have he (w : Ω) : popSum α x (ξ w) (ζ w) q t = liminf (fun n => f n w) atTop := by
    rw [← (tendsto_liveCutMass α x q (ξ w) (ζ w) t).liminf_eq]
    congr 1
    funext n
    exact (liveTrunc_eq_liveCutMass α q n x t (drivingArray h w)).symm
  simp_rw [he]
  refine (lintegral_liminf_le' (fun n => (hf n).aemeasurable)).trans ?_
  rw [liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun n => (iInf_le_of_le n (iInf_le _ le_rfl)).trans
    ((lintegral_map (measurable_liveTrunc_at α q n x t) hD).symm.trans_le
      (lintegral_liveTrunc_le h hq hk hneg n x t))

end GrowthFragmentationMartingales.N28
