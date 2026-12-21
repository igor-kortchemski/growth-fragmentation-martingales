/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EveDecomposition
public import GrowthFragmentationMartingales.Proofs.S42.EveRank

/-!
# From the jumps of the Eve path to `F_q(𝐗(t)) < ∞`

Let the Eve path `Z` be càdlàg almost surely, independent of the drivers `(ξ, ζ)` of the other
cells, and let `q ≥ 0` with `κ(q) ≤ 0`. If `∑_{0 < s ≤ t} |Δ₋ Z(s)|^q < ∞` almost surely, then
`F_q(𝐗(t)) < ∞` almost surely (`ae_popSumE_lt_top`).

The Eve path is moved into the space `DLoc` of càdlàg paths off a measurable null set, where the
discounted ranking of its jumps is measurable. Independence then makes the joint law a product.
Given the Eve path `f`, the daughters' part of `F_q(𝐗(t))` has mean at most
`B(f) = f(t)^q + ∑_{b_j ≤ t} z_j^q` (`lintegral_eveTail_le`), so its product with `(1 + B)⁻¹` has
mean at most `1`; and `B(Z) ≤ Z(t)^q + ∑_{s ≤ t} |Δ₋ Z(s)|^q < ∞` almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N20 N26

theorem popSum_array_eq_liminf (α q x : ℝ) (s : ℝ≥0) (D : DrivingArray) :
    popSum α x (fun u => (D u).1.1) (fun u => (D u).2) q s =
      liminf (fun n => liveTrunc α q n x s D) atTop := by
  rw [← (tendsto_liveCutMass α x q (fun u => (D u).1.1) (fun u => (D u).2) s).liminf_eq]
  congr 1
  funext n
  exact (liveTrunc_eq_liveCutMass α q n x s D).symm

theorem measurable_popSum_array (α q : ℝ) :
    Measurable (fun p : ℝ × ℝ≥0 × DrivingArray =>
      popSum α p.1 (fun u => (p.2.2 u).1.1) (fun u => (p.2.2 u).2) q p.2.1) := by
  simp_rw [popSum_array_eq_liminf]
  exact Measurable.liminf fun n => measurable_liveTrunc α q n

/-- The daughters' part of `F_q(𝐗(t))` with a càdlàg Eve path and a driving array. -/
noncomputable def eveTail (α q : ℝ) (t : ℝ≥0) (f : DLoc) (D : DrivingArray) : ℝ≥0∞ :=
  ∑' j, if eveJumpTime f.1 j ≤ t then
    popSum α (eveDaughterSize f.1 j) (fun u => (D (u ++ [j])).1.1) (fun u => (D (u ++ [j])).2) q
      (t - (eveJumpTime f.1 j).toNNReal)
  else 0

/-- The conditional bound `f(t)^q + ∑_{b_j ≤ t} z_j^q`. -/
noncomputable def eveBound (q : ℝ) (t : ℝ≥0) (f : DLoc) : ℝ≥0∞ :=
  birthWeight q (f.1 t) +
    ∑' j, if eveJumpTime f.1 j ≤ t then birthWeight q (eveDaughterSize f.1 j) else 0

theorem measurable_eveTail (α q : ℝ) (t : ℝ≥0) :
    Measurable (Function.uncurry (eveTail α q t)) := by
  change Measurable (fun p : DLoc × DrivingArray => eveTail α q t p.1 p.2)
  apply Measurable.tsum
  intro j
  have hr := measurable_eveRank_dloc j
  have hb : Measurable (fun p : DLoc × DrivingArray => eveJumpTime p.1.1 j) :=
    hr.1.comp measurable_fst
  have hz : Measurable (fun p : DLoc × DrivingArray => eveDaughterSize p.1.1 j) :=
    hr.2.comp measurable_fst
  have hsub : Measurable (fun p : DLoc × DrivingArray => fun u => p.2 (u ++ [j])) :=
    measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp measurable_snd
  exact ((measurable_popSum_array α q).comp
    (hz.prodMk ((measurable_const.sub hb.ennreal_toNNReal).prodMk hsub))).ite
    (measurableSet_le hb measurable_const) measurable_const

theorem measurable_eveBound (q : ℝ) (t : ℝ≥0) : Measurable (eveBound q t) := by
  refine ((measurable_birthWeight q).comp (DLoc.measurable_eval t)).add
    (Measurable.tsum fun j => ?_)
  have hr := measurable_eveRank_dloc j
  exact ((measurable_birthWeight q).comp hr.2).ite (measurableSet_le hr.1 measurable_const)
    measurable_const

theorem eveBound_le (q : ℝ) (t : ℝ≥0) (f : DLoc) :
    eveBound q t f ≤ birthWeight q (f.1 t) + jumpPowerSum f.1 q t := by
  unfold eveBound
  gcongr
  exact tsum_eveDaughter_le_jumpPowerSum f.1 q t

theorem measurable_eveTail_at (α q : ℝ) (t : ℝ≥0) (f : DLoc) :
    Measurable (eveTail α q t f) :=
  (measurable_eveTail α q t).of_uncurry_left

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Given the Eve path, the daughters' part has mean at most `eveBound`. -/
theorem lintegral_eveTail_le (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0) (f : DLoc) :
    (∫⁻ D, eveTail α q t f D ∂(μ.map (drivingArray h))) ≤ eveBound q t f := by
  rw [lintegral_map (measurable_eveTail_at α q t f) (measurable_drivingArray h)]
  refine le_trans (lintegral_mono fun w => ?_) (lintegral_popSumE_le (α := α) h hq hk hneg f.1 t)
  rw [popSumE_eq]
  exact le_add_self

private theorem inv_one_add_mul_le (a : ℝ≥0∞) : (1 + a)⁻¹ * a ≤ 1 := by
  by_cases ha : a = ⊤
  · simp [ha]
  · calc
      (1 + a)⁻¹ * a ≤ (1 + a)⁻¹ * (1 + a) := by gcongr; exact le_add_self
      _ = 1 := ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ha⟩)

/-- **Reduction of Lemma 4.3.** With an almost surely càdlàg Eve path independent of the other
drivers, whose negative jumps are `q`-summable up to time `t`, `F_q(𝐗(t)) < ∞` almost surely, for
`q ≥ 0` with `κ(q) ≤ 0`. -/
theorem ae_popSumE_lt_top (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hneg : c.levy (Iio 0) ≠ 0) {Z : Ω → Path}
    (hZm : ∀ t, Measurable fun w => Z w t) (hZc : ∀ᵐ w ∂μ, IsCadlag (Z w))
    (hind : IndepFun Z (fun w => (ξ w, ζ w)) μ) (t : ℝ≥0)
    (hJ : ∀ᵐ w ∂μ, jumpPowerSum (Z w) q t ≠ ⊤) :
    ∀ᵐ w ∂μ, popSumE α (Z w) (ξ w) (ζ w) q t < ⊤ := by
  classical
  have := (h.isDriver []).isProbabilityMeasure
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hZc)
  have hcad (w : Ω) (hw : w ∉ N) : IsCadlag (Z w) := by
    by_contra hc
    exact hw (hNsub hc)
  have hNae : ∀ᵐ w ∂μ, w ∉ N := ae_iff.mpr (by simpa using hN0)
  let Z' (w : Ω) : DLoc := if hw : w ∈ N then ⟨fun _ => 0, IsCadlag.const⟩ else ⟨Z w, hcad w hw⟩
  have hZ'eval (w : Ω) (s : ℝ≥0) : (Z' w).1 s = if w ∈ N then 0 else Z w s := by
    by_cases hw : w ∈ N <;> simp [Z', hw]
  have hZ'val (w : Ω) (hw : w ∉ N) : (Z' w).1 = Z w := by simp [Z', hw]
  let Zv (w : Ω) : Path := (Z' w).1
  have hZvm : Measurable Zv := measurable_pi_iff.mpr fun s => by
    change Measurable (fun w => (Z' w).1 s)
    simp_rw [hZ'eval]
    exact Measurable.ite hNm measurable_const (hZm s)
  have hZ'm : Measurable Z' := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap Z' (⨆ s : ℝ≥0,
      MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_pi_apply s).comp hZvm).comap_le
  let P (w : Ω) := (ξ w, ζ w)
  have hPm : Measurable P := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun s => ?_)
      (measurable_pi_iff.mpr fun u => (h.isDriver u).measurable_lifetime)
    exact (h.isDriver u).measurable s
  have hZm' : Measurable Z := measurable_pi_iff.mpr hZm
  have hZvae : Zv =ᵐ[μ] Z := by
    filter_upwards [hNae] with w hw
    exact hZ'val w hw
  -- independence of the modified Eve path and the drivers
  have hindv : IndepFun Zv P μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hZvm.aemeasurable hPm.aemeasurable).mpr
    have h1 : μ.map (fun w => (Zv w, P w)) = μ.map (fun w => (Z w, P w)) :=
      Measure.map_congr (hZvae.mono fun w hw => by simp only [hw])
    rw [h1, Measure.map_congr hZvae,
      (indepFun_iff_map_prod_eq_prod_map_map hZm'.aemeasurable hPm.aemeasurable).mp hind]
  have hD := measurable_drivingArray h
  have hDP : MeasurableSpace.comap (drivingArray h) inferInstance ≤
      MeasurableSpace.comap P inferInstance := by
    change MeasurableSpace.comap (drivingArray h)
      (⨆ u : Ulam, MeasurableSpace.comap (fun D : DrivingArray => D u) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun w => drivingArray h w u)
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) ≤ _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    refine sup_le ?_ ?_
    · change MeasurableSpace.comap (fun w => N4.driverPath (h.isDriver u) w) (⨆ s : ℝ≥0,
        MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro s
      rw [MeasurableSpace.comap_comp]
      have hm : Measurable (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.1 u s) :=
        (measurable_pi_apply s).comp ((measurable_pi_apply u).comp measurable_fst)
      rw [show (DLoc.eval s ∘ fun w => N4.driverPath (h.isDriver u) w) =
        (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.1 u s) ∘ P from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
    · have hm : Measurable (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.2 u) :=
        (measurable_pi_apply u).comp measurable_snd
      rw [show (Prod.snd ∘ fun w => drivingArray h w u) =
        (fun p : (Ulam → Path) × (Ulam → ℝ≥0∞) => p.2 u) ∘ P from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hm.comap_le
  have hindD : IndepFun Z' (drivingArray h) μ := by
    apply indep_of_indep_of_le hindv
    · change MeasurableSpace.comap Z' (⨆ s : ℝ≥0,
        MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro s
      rw [MeasurableSpace.comap_comp, show (DLoc.eval s ∘ Z') = (fun e : Path => e s) ∘ Zv from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
    · exact hDP
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ'm.aemeasurable hD.aemeasurable).mp hindD
  -- the weighted daughters' part has mean at most one
  let W (f : DLoc) : ℝ≥0∞ := (1 + eveBound q t f)⁻¹
  have hW : Measurable W := (measurable_const.add (measurable_eveBound q t)).inv
  let G (p : DLoc × DrivingArray) : ℝ≥0∞ := W p.1 * eveTail α q t p.1 p.2
  have hG : Measurable G := (hW.comp measurable_fst).mul (measurable_eveTail α q t)
  have hGw : Measurable (fun w => G (Z' w, drivingArray h w)) := hG.comp (hZ'm.prodMk hD)
  have hint : (∫⁻ w, G (Z' w, drivingArray h w) ∂μ) ≤ 1 := by
    rw [← lintegral_map hG (hZ'm.prodMk hD), hmap, lintegral_prod _ hG.aemeasurable]
    have hP' : IsProbabilityMeasure (μ.map Z') :=
      (Measure.isProbabilityMeasure_map_iff hZ'm.aemeasurable).mpr inferInstance
    calc
      (∫⁻ f, ∫⁻ D, G (f, D) ∂(μ.map (drivingArray h)) ∂(μ.map Z')) =
          ∫⁻ f, W f * ∫⁻ D, eveTail α q t f D ∂(μ.map (drivingArray h)) ∂(μ.map Z') := by
        refine lintegral_congr fun f => ?_
        change (∫⁻ D, W f * eveTail α q t f D ∂(μ.map (drivingArray h))) = _
        exact lintegral_const_mul _ (measurable_eveTail_at α q t f)
      _ ≤ ∫⁻ f, W f * eveBound q t f ∂(μ.map Z') := by
        gcongr with f
        exact lintegral_eveTail_le h hq hk hneg t f
      _ ≤ ∫⁻ _, 1 ∂(μ.map Z') := lintegral_mono fun f => inv_one_add_mul_le _
      _ = 1 := by simp
  have hGfin : ∀ᵐ w ∂μ, G (Z' w, drivingArray h w) < ⊤ :=
    ae_lt_top hGw (ne_top_of_le_ne_top ENNReal.one_ne_top hint)
  filter_upwards [hGfin, hNae, hJ] with w hGw' hw hJw
  have hval := hZ'val w hw
  have hBfin : eveBound q t (Z' w) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (eveBound_le q t (Z' w))
    rw [hval]
    refine ENNReal.add_ne_top.mpr ⟨?_, hJw⟩
    unfold birthWeight
    split_ifs <;> simp
  have hW0 : W (Z' w) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hBfin⟩)
  have htail : eveTail α q t (Z' w) (drivingArray h w) < ⊤ := by
    by_contra hc
    rw [not_lt_top_iff] at hc
    change W (Z' w) * eveTail α q t (Z' w) (drivingArray h w) < ⊤ at hGw'
    rw [hc, ENNReal.mul_top hW0] at hGw'
    exact lt_irrefl _ hGw'
  have he : popSumE α (Z w) (ξ w) (ζ w) q t =
      birthWeight q (Z w t) + eveTail α q t (Z' w) (drivingArray h w) := by
    rw [popSumE_eq, eveTail, hval]
    rfl
  rw [he]
  refine ENNReal.add_lt_top.mpr ⟨?_, htail⟩
  unfold birthWeight
  split_ifs <;> simp

end GrowthFragmentationMartingales.N28
