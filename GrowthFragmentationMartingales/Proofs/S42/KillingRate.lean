/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SubcriticalCompensation
public import GrowthFragmentationMartingales.Proofs.S42.SubcriticalGeneration
public import GrowthFragmentationMartingales.Proofs.S42.Extinction

@[expose] public section

open MeasureTheory Set
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N2Shift N5 N6 N20 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The integrated loss in a single cell's live power plus stopped daughter
birth power is the negative cumulant times its live occupation at the shifted power. -/
theorem lintegral_live_birth_killing (h : IsDriver c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hn : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) :
    (∫⁻ w, alivePow (cellProcess α x (ξ w) (ζ w)) q t ∂μ) +
      (∫⁻ w, cellCutBirthWeight α q x t (N4.driverPath h w, ζ w) ∂μ) +
      ENNReal.ofReal (-(c.kappa q).toReal) *
        (∫⁻ w, (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
          alivePow (cellProcess α x (ξ w) (ζ w)) (q + α) s.toNNReal) ∂μ) =
      birthWeight q x := by
  obtain ⟨hψ, hkt, hm, hm₁⟩ := subcritical_facts hk hn
  let R (w : Ω) : KilledDriver := (N4.driverPath h w, ζ w)
  let X (w : Ω) := motherPath α x (R w) t
  let P (w : Ω) := pastDaughterMass α x q t (R w)
  let F (w : Ω) := futureDaughterMass α x q t (R w)
  let L := ∫⁻ w, birthWeight q (X w) ∂μ
  let B := ∫⁻ w, P w ∂μ
  let O := ∫⁻ w, (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
    alivePow (cellProcess α x (ξ w) (ζ w)) (q + α) s.toNNReal) ∂μ
  let m := ENNReal.ofReal (subMean c q)
  let D := negativeMoment c q
  let K := ENNReal.ofReal (-(c.kappa q).toReal)
  have hR : Measurable R := (N4.measurable_driverPath h).prodMk h.measurable_lifetime
  have hP : Measurable P := (measurable_pastDaughterMass α x q t).comp hR
  have htest (w : Ω) : liveTest (fun _ => 1) (X w) * F w = F w := by
    by_cases hw : 0 < X w
    · simp [liveTest, hw]
    · have hzero : F w = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro j
        by_cases hj : (t : ℝ≥0∞) < negJumpTime (motherPath α x (R w)) j
        · by_cases hf : negJumpTime (motherPath α x (R w)) j = ⊤
          · have hs : negJumpSize (motherPath α x (R w)) j = 0 := by
              simp [negJumpSize, mt negJumpTime_ne_top_iff.mpr (not_not_intro hf)]
            change (if (t : ℝ≥0∞) < negJumpTime (motherPath α x (R w)) j then
              daughterBirthWeight α q x (R w) j else 0) = 0
            rw [ite_eq_left hj]
            change birthWeight q (negJumpSize (motherPath α x (R w)) j) = 0
            simp [hs, birthWeight]
          · let s := (negJumpTime (motherPath α x (R w)) j).toNNReal
            have he : (s : ℝ≥0∞) = negJumpTime (motherPath α x (R w)) j :=
              ENNReal.coe_toNNReal hf
            have hts : t ≤ s := (ENNReal.coe_lt_coe.mp (he.symm ▸ hj)).le
            have hl := pos_at_negJumpTime he.symm
            exact (hw (cellProcess_pos_of_le (h.cadlag w) hts hl)).elim
        · exact ite_eq_right hj
      rw [hzero, mul_zero]
  have hFL : (∫⁻ w, F w ∂μ) = m * L := by
    have hh := lintegral_live_future_sub (α := α) h hq hk hn hx t
    change (∫⁻ w, liveTest (fun _ => 1) (X w) * F w ∂μ) = m * L at hh
    simpa only [htest] using hh
  have hbal : B + m * L = m * birthWeight q x := by
    rw [← hFL, ← lintegral_add_left hP]
    simp_rw [P, F, past_add_future]
    rw [show (∫⁻ w, ∑' j, daughterBirthWeight α q x (R w) j ∂μ) =
        ENNReal.ofReal (x ^ q * subMean c q) from lintegral_tsum_daughterBirthWeight_sub h hq hk hn hx,
      birthWeight, ite_eq_left hx, ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), mul_comm]
  have hBO : B = D * O := by
    exact lintegral_cellCutBirthWeight_eq_occupation_sub h hq hk hn hx t
  have hψtop : c.Psi q ≠ ⊤ := ne_top_of_lt (hψ.trans_le le_top)
  have hkr : (c.kappa q).toReal ≤ 0 := by
    simpa using EReal.toReal_le_toReal hk (kappa_ne_bot c q) EReal.zero_ne_top
  have hψr : (c.Psi q).toReal < 0 := by
    have hh := hψ
    rw [← EReal.coe_toReal hψtop (psi_ne_bot c q)] at hh
    exact_mod_cast hh
  have hDfin : D ≠ ⊤ := negativeMoment_ne_top_of_kappa_ne_top hkt
  have hsum : (c.kappa q).toReal = (c.Psi q).toReal + D.toReal := by
    rw [Characteristics.kappa, ← negativeMoment_def, EReal.toReal_add hψtop (psi_ne_bot c q)
      (by simpa using hDfin) (EReal.coe_ennreal_ne_bot _), EReal.toReal_coe_ennreal]
  have hmD : m * (D + K) = D := by
    have he : subMean c q * (D.toReal + -(c.kappa q).toReal) = D.toReal := by
      unfold subMean
      rw [show D.toReal + -(c.kappa q).toReal = -(c.Psi q).toReal by linarith]
      field_simp [hψr.ne]
      linarith
    change ENNReal.ofReal (subMean c q) * (D + ENNReal.ofReal (-(c.kappa q).toReal)) = D
    rw [← ENNReal.ofReal_toReal hDfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (neg_nonneg.mpr hkr),
      ← ENNReal.ofReal_mul hm.le, he, ENNReal.ofReal_toReal hDfin]
  change L + B + K * O = _
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top).mp
  calc
    m * (L + B + K * O) = m * L + (m * (D + K)) * O := by rw [hBO]; ring
    _ = _ := by rw [hmD, ← hBO, add_comm, hbal]

section Population

variable {Y : Ω → Ulam → Path} {Z : Ω → Ulam → ℝ≥0∞}
variable (h : IsCellDriving c Y Z μ)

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

private theorem measurable_birthTime_previous (h : IsCellDriving c Y Z μ) (α x : ℝ)
    {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable[previousFiltration h n, _] (fun w => birthTime α x (Y w) (Z w) u) := by
  cases n with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    subst u
    exact measurable_const
  | succ n =>
    exact (measurable_birthTime_generation h (n := n) u hu).mono
      (genFiltration_le_previousFiltration h α x (Nat.lt_succ_self n)) le_rfl

include h in
/-- The expected live mass of one generation, its realized daughter births,
and its cumulative losses together equal its birth mass at the cut. -/
theorem lintegral_generation_killing {α x q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hn : c.levy (Iio 0) ≠ 0) (n : ℕ) (t : ℝ≥0) :
    (∫⁻ w, generationTest α x (Y w) (Z w) n (birthWeight q) t ∂μ) +
      (∫⁻ w, bornBirthMass α x q (Y w) (Z w) t (n + 1) ∂μ) +
      ENNReal.ofReal (-(c.kappa q).toReal) *
        (∫⁻ w, generationOccupation α x (Y w) (Z w) n (q + α) t ∂μ) =
      ∫⁻ w, bornBirthMass α x q (Y w) (Z w) t n ∂μ := by
  let U := {u : Ulam // u.length = n}
  let K := ENNReal.ofReal (-(c.kappa q).toReal)
  let A (w : Ω) (u : U) := (initialSize α x (Y w) (Z w) u, birthTime α x (Y w) (Z w) u)
  let L (p : (ℝ × ℝ≥0∞) × KilledDriver) :=
    if p.1.2 ≤ (t : ℝ≥0∞) then birthWeight q (motherPath α p.1.1 p.2 (t - p.1.2.toNNReal)) else 0
  let B (p : (ℝ × ℝ≥0∞) × KilledDriver) :=
    if p.1.2 ≤ (t : ℝ≥0∞) then cellCutBirthWeight α q p.1.1 (t - p.1.2.toNNReal) p.2 else 0
  let O (p : (ℝ × ℝ≥0∞) × KilledDriver) :=
    if p.1.2 ≤ (t : ℝ≥0∞) then cutOccupation α p.1.1 (q + α) (t - p.1.2.toNNReal) p.2 else 0
  let D (w : Ω) (u : U) := drivingArray h w u.1
  let E (p : ℝ × ℝ≥0∞) := if p.2 ≤ (t : ℝ≥0∞) then birthWeight q p.1 else 0
  have ht : Measurable (fun p : (ℝ × ℝ≥0∞) × KilledDriver => t - p.1.2.toNNReal) :=
    measurable_const.sub measurable_fst.snd.ennreal_toNNReal
  have hcut : MeasurableSet {p : (ℝ × ℝ≥0∞) × KilledDriver | p.1.2 ≤ (t : ℝ≥0∞)} :=
    measurableSet_le measurable_fst.snd measurable_const
  have hL : Measurable L := ((measurable_birthWeight q).comp
    (measurable_cellProcess_eval measurable_fst.fst measurable_snd.fst measurable_snd.snd ht α)).ite
      hcut measurable_const
  have hB : Measurable B := (measurable_cellCutBirthWeight measurable_fst.fst ht measurable_snd α q).ite
    hcut measurable_const
  have hO : Measurable O := (measurable_cutOccupation measurable_fst.fst ht measurable_snd α (q + α)).ite
    hcut measurable_const
  have hAm (u : U) : Measurable[previousFiltration h u.1.length, inferInstance] (fun w => A w u) :=
    (measurable_initialSize_previousFiltration h α x u.1 le_rfl).prodMk
      (measurable_birthTime_previous h α x u.1 le_rfl)
  have hAm' (u : U) : Measurable (fun w => A w u) := (hAm u).mono ((previousFiltration h).le _) le_rfl
  have hD (u : U) : Measurable (fun w => D w u) := (measurable_drivingArray h).eval
  have hpair (u : U) : Measurable (fun w => (A w u, D w u)) := (hAm' u).prodMk (hD u)
  have hLs (w : Ω) : generationTest α x (Y w) (Z w) n (birthWeight q) t =
      ∑' u : U, L (A w u, D w u) := by
    apply tsum_congr
    intro u
    by_cases hw : birthTime α x (Y w) (Z w) u ≤ (t : ℝ≥0∞)
    · simp [L, A, D, cellAt, hw, cell_eq_cellProcess', motherPath, drivingArray, N4.driverPath]
    · simp [L, A, cellAt, hw, birthWeight]
  have hBs : (fun w => bornBirthMass α x q (Y w) (Z w) t (n + 1)) =ᵐ[μ]
      fun w => ∑' u : U, B (A w u, D w u) :=
    ae_bornBirthMass_eq_tsum_cellCutBirthWeight h α x q n t
  have hOs (w : Ω) : generationOccupation α x (Y w) (Z w) n (q + α) t =
      ∑' u : U, O (A w u, D w u) := by
    rw [generationOccupation_eq_tsum_lintegral h]
    apply tsum_congr
    intro u
    simp only [O, A, D, cutOccupation, cell_eq_cellProcess']
    rfl
  have hEs : (fun w => bornBirthMass α x q (Y w) (Z w) t n) =ᵐ[μ]
      fun w => ∑' u : U, E (A w u) := by
    filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x q)] with w hw
    apply tsum_congr
    intro u
    simp only [E, A, hw u.1]
  have hp (u : U) (a : ℝ × ℝ≥0∞) :
      (∫⁻ w, L (a, D w u) ∂μ) + (∫⁻ w, B (a, D w u) ∂μ) +
        K * (∫⁻ w, O (a, D w u) ∂μ) = E a := by
    by_cases ha : a.2 ≤ (t : ℝ≥0∞)
    · by_cases hx : 0 < a.1
      · simp only [L, B, O, E, K, cutOccupation, ha, ite_true]
        exact lintegral_live_birth_killing (α := α) (h.isDriver u.1) hq hk hn hx (t - a.2.toNNReal)
      · have hb (w : Ω) : cellCutBirthWeight α q a.1 (t - a.2.toNNReal) (D w u) = 0 := by
          apply ENNReal.tsum_eq_zero.mpr
          intro j
          simp [negJumpSize_motherPath_dead_start hx, birthWeight]
        have ho (w : Ω) : cutOccupation α a.1 (q + α) (t - a.2.toNNReal) (D w u) = 0 := by
          unfold cutOccupation
          simp [motherPath, alivePow, cellProcess, hx]
        simp [L, B, O, E, ha, hx, motherPath, cellProcess, birthWeight, hb, ho]
    · simp [L, B, O, E, ha]
  let F (p : (ℝ × ℝ≥0∞) × KilledDriver) := L p + B p + K * O p
  have hF : Measurable F := (hL.add hB).add (hO.const_mul K)
  have hL' (u : U) : Measurable (fun w => L (A w u, D w u)) := hL.comp (hpair u)
  have hB' (u : U) : Measurable (fun w => B (A w u, D w u)) := hB.comp (hpair u)
  have hO' (u : U) : Measurable (fun w => O (A w u, D w u)) := hO.comp (hpair u)
  rw [lintegral_congr_ae (ae_of_all _ hLs), lintegral_congr_ae hBs,
    lintegral_congr_ae (ae_of_all _ hOs), lintegral_congr_ae hEs,
    lintegral_tsum (fun u => (hL' u).aemeasurable),
    lintegral_tsum (fun u => (hB' u).aemeasurable),
    lintegral_tsum (fun u => (hO' u).aemeasurable), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  rw [lintegral_tsum (f := fun u : U => fun w => E (A w u)) (fun u =>
    ((((measurable_birthWeight q).comp measurable_fst).ite
      (measurableSet_le measurable_snd measurable_const) measurable_const).comp (hAm' u)).aemeasurable)]
  apply tsum_congr
  intro u
  have hlocal (a : ℝ × ℝ≥0∞) :
      (∫⁻ w, F (a, D w u) ∂μ) = E a := by
    have hm : Measurable (fun w => (a, D w u)) := measurable_const.prodMk (hD u)
    change (∫⁻ w, L (a, D w u) + B (a, D w u) + K * O (a, D w u) ∂μ) = _
    have hLa : Measurable (fun w => L (a, D w u)) := hL.comp hm
    have hBa : Measurable (fun w => B (a, D w u)) := hB.comp hm
    have hOa : Measurable (fun w => O (a, D w u)) := hO.comp hm
    have hsum : Measurable (fun w => L (a, D w u) + B (a, D w u)) := hLa.add hBa
    rw [lintegral_add_left hsum, lintegral_add_left hLa, lintegral_const_mul _ hOa]
    exact hp u a
  calc
    _ = ∫⁻ w, F (A w u, D w u) ∂μ := by
      change _ = ∫⁻ w, L (A w u, D w u) + B (A w u, D w u) + K * O (A w u, D w u) ∂μ
      have hsum : Measurable (fun w => L (A w u, D w u) + B (A w u, D w u)) := (hL' u).add (hB' u)
      rw [lintegral_add_left hsum, lintegral_add_left (hL' u),
        lintegral_const_mul _ (hO' u)]
    _ = _ := by
      rw [lintegral_previous_cellDriver h u.1 (hAm u) hF]
      exact lintegral_congr fun w => hlocal (A w u)

end Population

end GrowthFragmentationMartingales.N28
