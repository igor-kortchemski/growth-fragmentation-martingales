/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.BirthCompensator
public import GrowthFragmentationMartingales.Proofs.Area.GenerationOccupation

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N5 N6 N20 N21

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The sum of the contribution of every child in generation `n+1` grouped by parent. -/
theorem tsum_generation_cons (n : ℕ) (f : Ulam → ℝ≥0∞) :
    (∑' u : {u : Ulam // u.length = n + 1}, f u.val) =
      ∑' u : {u : Ulam // u.length = n}, ∑' j : ℕ, f (j :: u.val) := by
  let e (v : {u : Ulam // u.length = n} × ℕ) : {u : Ulam // u.length = n + 1} :=
    ⟨v.2 :: v.1.val, by simp [v.1.property]⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨v, hv⟩, j⟩ h
      have hh : i :: u = j :: v := congrArg Subtype.val h
      obtain ⟨rfl, rfl⟩ := List.cons.inj hh
      rfl
    · rintro ⟨v, hv⟩
      cases v with
      | nil => simp at hv
      | cons j u => exact ⟨(⟨u, Nat.succ.inj hv⟩, j), rfl⟩
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.ofBijective e he).tsum_eq (fun v => f v.val)).symm

/-- At each observation time, the birth weight of generation `n+1` sums stopped
contributions from its generation-`n) parents. -/
theorem ae_bornBirthMass_eq_tsum_cellCutBirthWeight (h : IsCellDriving c ξ ζ μ) (α x q : ℝ)
    (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ w ∂μ, bornBirthMass α x q (ξ w) (ζ w) t (n + 1) =
      ∑' u : {u : Ulam // u.length = n},
        if birthTime α x (ξ w) (ζ w) u ≤ (t : ℝ≥0∞) then
          cellCutBirthWeight α q (initialSize α x (ξ w) (ζ w) u)
            (t - (birthTime α x (ξ w) (ζ w) u).toNNReal) (drivingArray h w u)
        else 0 := by
  filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x q)] with w hw
  unfold bornBirthMass
  rw [tsum_generation_cons n (fun u => if birthTime α x (ξ w) (ζ w) u ≤ (t : ℝ≥0∞) then
    birthWeight q (cell α x (ξ w) (ζ w) u 0) else 0)]
  refine tsum_congr fun u => ?_
  let b := birthTime α x (ξ w) (ζ w) u
  let f := cell α x (ξ w) (ζ w) u
  have hf : f = motherPath α (initialSize α x (ξ w) (ζ w) u) (drivingArray h w u) :=
    cell_eq_cellProcess' α x (ξ w) (ζ w) u
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left (show birthTime α x (ξ w) (ζ w) u ≤ (t : ℝ≥0∞) from hb)]
    have hb' : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hbt : b.toNNReal ≤ t := (ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal hb']))
    unfold cellCutBirthWeight
    refine tsum_congr fun j => ?_
    have he : b + negJumpTime f j ≤ (t : ℝ≥0∞) ↔
        negJumpTime f j ≤ ((t - b.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      conv_lhs => rhs; rw [← add_tsub_cancel_of_le hbt, ENNReal.coe_add, ENNReal.coe_toNNReal hb']
      exact ENNReal.add_le_add_iff_left hb'
    change (if b + negJumpTime f j ≤ (t : ℝ≥0∞) then
      birthWeight q (cell α x (ξ w) (ζ w) (j :: u.val) 0) else 0) = _
    have hj : initialSize α x (ξ w) (ζ w) (j :: u.val) = negJumpSize f j := rfl
    simp only [hw (j :: u.val), he, hj, ← hf]
    rfl
  · rw [ite_eq_right hb]
    refine ENNReal.tsum_eq_zero.mpr fun j => ?_
    have hn : ¬ birthTime α x (ξ w) (ζ w) (j :: u.val) ≤ (t : ℝ≥0∞) :=
      fun hh => hb (le_self_add.trans hh)
    exact ite_eq_right hn

private theorem lintegral_liveCellAt_eq {α x q : ℝ} (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (u : Ulam) (t : ℝ≥0) :
    (∫⁻ s in Icc (0 : ℝ) (t : ℝ), birthWeight q (cellAt α x y l u s.toNNReal)) =
      if birthTime α x y l u ≤ (t : ℝ≥0∞) then
        ∫⁻ s in Icc (0 : ℝ) ((t - (birthTime α x y l u).toNNReal : ℝ≥0) : ℝ),
          alivePow (cell α x y l u) q s.toNNReal
      else 0 := by
  let b := birthTime α x y l u
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · rw [ite_eq_left hb]
    have hfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hbt : b.toNNReal ≤ t := ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal hfin])
    let β : ℝ := b.toNNReal
    have hb₀ : 0 ≤ β := NNReal.coe_nonneg _
    have hcoe : ((t - b.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - β := NNReal.coe_sub hbt
    let g (s : ℝ) := alivePow (cell α x y l u) q s.toNNReal
    have hcut : (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
        birthWeight q (cellAt α x y l u s.toNNReal)) =
        ∫⁻ s in Icc β (t : ℝ), g (s - β) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro s
      by_cases hs : s ∈ Icc (0 : ℝ) (t : ℝ)
      · rw [indicator_of_mem hs]
        have hbs : b ≤ (s.toNNReal : ℝ≥0∞) ↔ β ≤ s := by
          rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe,
            ← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]
        by_cases hbs' : β ≤ s
        · rw [indicator_of_mem (show s ∈ Icc β (t : ℝ) from ⟨hbs', hs.2⟩)]
          have he : s.toNNReal - b.toNNReal = (s - β).toNNReal := by
            exact NNReal.eq (by rw [NNReal.coe_sub ((ENNReal.coe_le_coe.mp
              (by simpa only [ENNReal.coe_toNNReal hfin] using hbs.mpr hbs'))),
              Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ (sub_nonneg.mpr hbs')])
          have hcell := hbs.mpr hbs'
          change birthTime α x y l u ≤ (s.toNNReal : ℝ≥0∞) at hcell
          change s.toNNReal - (birthTime α x y l u).toNNReal = _ at he
          simp only [cellAt, hcell, ite_true, he, g, alivePow, birthWeight]
        · rw [indicator_of_notMem (show s ∉ Icc β (t : ℝ) from fun hh => hbs' hh.1)]
          have hn : ¬ birthTime α x y l u ≤ (s.toNNReal : ℝ≥0∞) := hbs' ∘ hbs.mp
          simp [cellAt, hn, birthWeight]
      · exact (indicator_of_notMem hs _).trans (indicator_of_notMem
          (show s ∉ Icc β (t : ℝ) from fun h' => hs ⟨hb₀.trans h'.1, h'.2⟩) _).symm
    rw [hcut, hcoe]
    let e := MeasurableEquiv.addRight (-β)
    have hmp : MeasurePreserving e (volume : Measure ℝ) volume :=
      measurePreserving_add_right volume (-β)
    have he : e ⁻¹' Icc (0 : ℝ) ((t : ℝ) - β) = Icc β (t : ℝ) := by
      ext s
      change 0 ≤ s + -β ∧ s + -β ≤ (t : ℝ) - β ↔ β ≤ s ∧ s ≤ (t : ℝ)
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp' := hmp.restrict_preimage (s := Icc (0 : ℝ) ((t : ℝ) - β)) measurableSet_Icc
    rw [he] at hmp'
    have heval (a : ℝ) : e a = a - β := by change a + -β = a - β; ring
    simpa only [heval] using hmp'.lintegral_comp_emb e.measurableEmbedding g
  · rw [ite_eq_right hb]
    refine (setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_).trans lintegral_zero
    have hs' : s.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
    have hn : ¬ birthTime α x y l u ≤ (s.toNNReal : ℝ≥0∞) := fun he => hb (he.trans (ENNReal.coe_le_coe.mpr hs'))
    simp [cellAt, birthWeight, hn]

/-- The compensator of a generation's daughter births is the occupation integral
observable in the enriched population, with the negative jump moment as its coefficient. -/
theorem generationOccupation_eq_tsum_lintegral (h : IsCellDriving c ξ ζ μ) (α x q : ℝ)
    (n : ℕ) (t : ℝ≥0) (w : Ω) :
    generationOccupation α x (ξ w) (ζ w) n q t =
      ∑' u : {u : Ulam // u.length = n},
        if birthTime α x (ξ w) (ζ w) u ≤ (t : ℝ≥0∞) then
          ∫⁻ s in Icc (0 : ℝ) ((t - (birthTime α x (ξ w) (ζ w) u).toNNReal : ℝ≥0) : ℝ),
            alivePow (cell α x (ξ w) (ζ w) u) q s.toNNReal
        else 0 := by
  unfold generationOccupation generationTest
  rw [lintegral_tsum]
  · exact tsum_congr fun u => lintegral_liveCellAt_eq (ξ w) (ζ w) u t
  · intro u
    exact ((measurable_birthWeight q).comp
      (measurable_cellAt_param (x := fun _ => x)
        (y := fun (_ : ℝ) v => N4.driverPath (h.isDriver v) w)
        (l := fun _ v => ζ w v) measurable_const (fun _ => measurable_const)
        (fun _ => measurable_const) α u measurable_real_toNNReal)).aemeasurable

private noncomputable def cutOccupation (α x q : ℝ) (t : ℝ≥0) (d : KilledDriver) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) (t : ℝ), alivePow (motherPath α x d) q s.toNNReal

private theorem measurable_cutOccupation {A : Type*} [MeasurableSpace A]
    {x : A → ℝ} {t : A → ℝ≥0} {d : A → KilledDriver}
    (hx : Measurable x) (ht : Measurable t) (hd : Measurable d) (α q : ℝ) :
    Measurable (fun z => cutOccupation α (x z) q (t z) (d z)) := by
  let f (z : A × ℝ) := motherPath α (x z.1) (d z.1) z.2.toNNReal
  have hf : Measurable f := measurable_cellProcess_eval
    (hx.comp measurable_fst) (hd.fst.comp measurable_fst) (hd.snd.comp measurable_fst)
    (measurable_real_toNNReal.comp measurable_snd) α
  have hA : Measurable (fun z : A × ℝ => if z.2 ∈ Icc (0 : ℝ) (t z.1 : ℝ) then
      birthWeight q (f z) else 0) := (measurable_birthWeight q |>.comp hf).ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (ht.comp measurable_fst))))
    measurable_const
  have hg (z : A) : cutOccupation α (x z) q (t z) (d z) =
      ∫⁻ s, if s ∈ Icc (0 : ℝ) (t z : ℝ) then birthWeight q (f (z, s)) else 0 := by
    unfold cutOccupation
    rw [← lintegral_indicator measurableSet_Icc]
    exact lintegral_congr fun s => by
      by_cases hs : s ∈ Icc (0 : ℝ) (t z : ℝ) <;> simp [hs, Set.indicator, alivePow, birthWeight, f]
  simp_rw [hg]
  exact hA.lintegral_prod_right'

private theorem measurable_birthTime_previous (h : IsCellDriving c ξ ζ μ) (α x : ℝ)
    {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable[previousFiltration h n, _] (fun w => birthTime α x (ξ w) (ζ w) u) := by
  cases n with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    subst u
    exact measurable_const
  | succ n =>
    exact (measurable_birthTime_generation h (n := n) u hu).mono
      (genFiltration_le_previousFiltration h α x (Nat.lt_succ_self n)) le_rfl

/-- On every event determined by the preceding driver rows, the expected stopped birth
weight agrees with the expected compensator. -/
theorem setLIntegral_bornBirthMass_eq_compensator (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (n : ℕ) (t : ℝ≥0)
    {S : Set Ω} (hS : MeasurableSet[previousFiltration h n] S) :
    (∫⁻ w in S, bornBirthMass α x q (ξ w) (ζ w) t (n + 1) ∂μ) =
      ∫⁻ w in S, N2Shift.negativeMoment c q *
        generationOccupation α x (ξ w) (ζ w) n (q + α) t ∂μ := by
  obtain ⟨A, hA, rfl⟩ := hS
  have := (h.isDriver []).isProbabilityMeasure
  let M := N2Shift.negativeMoment c q
  let U := {u : Ulam // u.length = n}
  let P := {v : Ulam // v.length < n} → KilledDriver
  let R := previous h n
  let S := R ⁻¹' A
  have hR : Measurable R := measurable_previous h n
  have hS : MeasurableSet S := hR hA
  let D (u : U) (w : Ω) := drivingArray h w u.val
  have hD (u : U) : Measurable (D u) := (measurable_drivingArray h).eval
  have hI (u : U) : IndepFun R (D u) μ := by
    let T : Set Ulam := {v | v.length = n}
    have hd : Disjoint {v : Ulam | v.length < n} T := Set.disjoint_left.mpr
      fun _ hlt he => (Nat.ne_of_lt hlt) he
    exact ((iIndepFun_drivingArray h).indepFun_set _ _ hd
      (fun v => (measurable_drivingArray h).eval (a := v))).comp measurable_id
      (measurable_pi_apply (⟨u.val, u.property⟩ : T))
  have hs (u : U) := measurable_initialSize_previousFiltration h α x u.val u.property.le
  have hb (u : U) := measurable_birthTime_previous h α x u.val u.property.le
  choose z hz hez using fun u : U => (hs u).exists_eq_measurable_comp
  choose b hb' heb using fun u : U => (hb u).exists_eq_measurable_comp
  let B (u : U) (p : P × KilledDriver) : ℝ≥0∞ := if b u p.1 ≤ (t : ℝ≥0∞) then
    cellCutBirthWeight α q (z u p.1) (t - (b u p.1).toNNReal) p.2 else 0
  let K (u : U) (p : P × KilledDriver) : ℝ≥0∞ := if b u p.1 ≤ (t : ℝ≥0∞) then
    M * cutOccupation α (z u p.1) (q + α) (t - (b u p.1).toNNReal) p.2 else 0
  have hmB (u : U) : Measurable (B u) :=
    (measurable_cellCutBirthWeight ((hz u).comp measurable_fst)
      (measurable_const.sub ((hb' u).comp measurable_fst).ennreal_toNNReal)
      measurable_snd α q).ite
      (measurableSet_le ((hb' u).comp measurable_fst) measurable_const) measurable_const
  have hmK (u : U) : Measurable (K u) :=
    ((measurable_cutOccupation ((hz u).comp measurable_fst)
      (measurable_const.sub ((hb' u).comp measurable_fst).ennreal_toNNReal)
      measurable_snd α (q + α)).const_mul M).ite
      (measurableSet_le ((hb' u).comp measurable_fst) measurable_const) measurable_const
  have he (u : U) (p : P) :
      (∫⁻ w, B u (p, D u w) ∂μ) = ∫⁻ w, K u (p, D u w) ∂μ := by
    by_cases hbt : b u p ≤ (t : ℝ≥0∞)
    · by_cases hx : 0 < z u p
      · simp only [B, K, hbt, ite_true]
        have hK := measurable_cutOccupation (x := fun (_ : Ω) => z u p)
          (t := fun _ => t - (b u p).toNNReal) measurable_const measurable_const (hD u) α (q + α)
        rw [lintegral_const_mul _ hK]
        exact lintegral_cellCutBirthWeight_eq_occupation (h.isDriver u.val) hq hneg hx _
      · have ho (w : Ω) : cutOccupation α (z u p) (q + α) (t - (b u p).toNNReal) (D u w) = 0 := by
          unfold cutOccupation
          have hg (s : ℝ) : alivePow (motherPath α (z u p) (D u w)) (q + α) s.toNNReal = 0 := by
            simp [alivePow, motherPath, cellProcess, hx]
          simp_rw [hg, lintegral_zero]
        have hz' (d : KilledDriver) : cellCutBirthWeight α q (z u p) (t - (b u p).toNNReal) d = 0 := by
          unfold cellCutBirthWeight
          refine ENNReal.tsum_eq_zero.mpr fun j => ?_
          simp [negJumpSize_motherPath_dead_start hx, birthWeight]
        simp [B, K, hbt, ho, hz']
    · simp [B, K, hbt]
  have htest (F : P × KilledDriver → ℝ≥0∞) (hF : Measurable F) (u : U) :
      (∫⁻ w in S, F (R w, D u w) ∂μ) =
        ∫⁻ a in A, (∫⁻ w, F (a, D u w) ∂μ) ∂μ.map R := by
    let G (p : P × KilledDriver) := (A.indicator (fun a => F (a, p.2))) p.1
    have hG : Measurable G := hF.indicator (measurable_fst hA)
    have hpre : (fun w => S.indicator (fun w => F (R w, D u w)) w) =
        fun w => G (R w, D u w) := by
      funext w
      by_cases hw : R w ∈ A <;> simp [G, S, Set.indicator, hw]
    rw [← lintegral_indicator hS, hpre,
      ← lintegral_map hG (hR.prodMk (hD u)),
      (hI u).map_prod_eq_prod_map_map hR.aemeasurable (hD u).aemeasurable,
      lintegral_prod _ hG.aemeasurable, ← lintegral_indicator hA]
    apply lintegral_congr
    intro a
    have hm : Measurable (fun y => G (a, y)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map hm (hD u)]
    by_cases ha : a ∈ A <;> simp [G, ha]
  have hborn : (fun w => bornBirthMass α x q (ξ w) (ζ w) t (n + 1)) =ᵐ[μ]
      fun w => ∑' u, B u (R w, D u w) := by
    filter_upwards [ae_bornBirthMass_eq_tsum_cellCutBirthWeight h α x q n t] with w hw
    rw [hw]
    refine tsum_congr fun u => ?_
    have hbu := congrFun (heb u) w
    have hzu := congrFun (hez u) w
    simp only [Function.comp_apply] at hbu hzu
    simp only [B, D, R, ← hbu, ← hzu]
  have hocc (w : Ω) : M * generationOccupation α x (ξ w) (ζ w) n (q + α) t =
      ∑' u, K u (R w, D u w) := by
    rw [generationOccupation_eq_tsum_lintegral h, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    have hbu := congrFun (heb u) w
    have hzu := congrFun (hez u) w
    simp only [Function.comp_apply] at hbu hzu
    simp only [K, cutOccupation, D, R, ← hbu, ← hzu, cell_eq_cellProcess']
    split_ifs
    · rfl
    · exact mul_zero _
  change (∫⁻ w in S, bornBirthMass α x q (ξ w) (ζ w) t (n + 1) ∂μ) = _
  have hB' (u : U) : Measurable (fun w => B u (R w, D u w)) :=
    (hmB u).comp (hR.prodMk (hD u))
  have hK' (u : U) : Measurable (fun w => K u (R w, D u w)) :=
    (hmK u).comp (hR.prodMk (hD u))
  rw [lintegral_congr_ae (ae_restrict_of_ae hborn), lintegral_congr hocc,
    lintegral_tsum (fun u => (hB' u).aemeasurable), lintegral_tsum (fun u => (hK' u).aemeasurable)]
  refine tsum_congr fun u => ?_
  rw [htest _ (hmB u), htest _ (hmK u)]
  exact lintegral_congr (he u)

end GrowthFragmentationMartingales.N26
