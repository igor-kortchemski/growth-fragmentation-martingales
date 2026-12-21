/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.RowTrajectory
public import GrowthFragmentationMartingales.Proofs.P41.OrdinaryRows

public section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

local instance : MeasurableSpace Ulam := ⊤

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

private def appendRow {A : Type*} {n : ℕ} (p : Finset.Iic n → A) (d : A) :
    Finset.Iic (n + 1) → A := fun i =>
  if h : i.val ≤ n then p ⟨i.val, Finset.mem_Iic.mpr h⟩ else d

private theorem appendRow_frestrictLe {A : Type*} (r : ℕ → A) (n : ℕ) :
    appendRow (frestrictLe n r) (r (n + 1)) = frestrictLe (n + 1) r := by
  funext i
  by_cases hi : i.val ≤ n
  · simp [appendRow, hi, frestrictLe_apply]
  · have he : i.val = n + 1 := le_antisymm (Finset.mem_Iic.mp i.2) (by omega)
    simp [appendRow, frestrictLe_apply, he]

private theorem measurable_appendRow {A : Type*} [MeasurableSpace A] (n : ℕ) :
    Measurable (fun p : (Finset.Iic n → A) × A => appendRow p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val ≤ n
  · simp only [appendRow, dite_eq_left hi]
    exact (measurable_pi_apply (⟨i.val, Finset.mem_Iic.mpr hi⟩ : Finset.Iic n)).comp measurable_fst
  · simp only [appendRow, dite_eq_right hi]
    exact measurable_snd

private theorem measurableSet_prefixMatch (ℓ : ℕ → ℕ) (n : ℕ) :
    MeasurableSet {r : Finset.Iic n → (Ulam → Ω) × ℕ | ∀ i, (r i).2 = ℓ i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i).snd measurable_const

omit [MeasurableSpace Ω] in
private theorem appendRow_match {n : ℕ} (ℓ : ℕ → ℕ) (r : Finset.Iic n → (Ulam → Ω) × ℕ)
    (p : (Ulam → Ω) × ℕ) :
    (∀ i : Finset.Iic (n + 1), (appendRow r p i).2 = ℓ i) ↔
      (∀ i : Finset.Iic n, (r i).2 = ℓ i) ∧ p.2 = ℓ (n + 1) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [appendRow, Finset.mem_Iic.mp i.2] using
        h ⟨i.val, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩
    · simpa [appendRow] using h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
  · rintro ⟨hr, hp⟩ i
    by_cases hi : i.val ≤ n
    · simpa [appendRow, hi] using hr ⟨i.val, Finset.mem_Iic.mpr hi⟩
    · have he : i.val = n + 1 := le_antisymm (Finset.mem_Iic.mp i.2) (by omega)
      simp [appendRow, he, hp]

/-- Finite marginal with a prescribed tag prefix and an arbitrary nonnegative test of the
revealed driving rows. -/
theorem lintegral_taggedRowTrajectory_prefix (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    {x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    (ℓ : ℕ → ℕ) (n : ℕ) {F : (Finset.Iic n → Ulam → Ω) → ℝ≥0∞} (hF : Measurable F) :
    let _ := hξ.isProbabilityMeasure
    (∫⁻ r, (if ∀ i : Finset.Iic n, (r i).2 = ℓ i then
      F (frestrictLe n (fun i => (r i).1)) else 0) ∂taggedRowTrajectory hξ α x hq hneg) =
      (ENNReal.ofReal (x ^ q))⁻¹ * ∫⁻ r,
        birthWeight q (rowStart α x ξ ζ (fun i => (r i, ℓ i)) (n + 1)) * F (frestrictLe n r)
        ∂Measure.infinitePi (fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ) := by
  classical
  let := hξ.isProbabilityMeasure
  let T := taggedRowTrajectory hξ α x hq hneg
  let R := Measure.infinitePi fun _ : Ulam => μ
  let M := Measure.infinitePi fun _ : ℕ => R
  let k := (ENNReal.ofReal (x ^ q))⁻¹
  have hk : k ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne'
  induction n with
  | zero =>
    let H (d : Ulam → Ω) := F (fun _ => d)
    have hH : Measurable H := hF.comp (Measurable.of_eval fun _ => measurable_id)
    have ht (r : ℕ → (Ulam → Ω) × ℕ) :
        (if ∀ i : Finset.Iic 0, (r i).2 = ℓ i then F (frestrictLe 0 (fun i => (r i).1)) else 0) =
          if (r 0).2 = ℓ 0 then H (r 0).1 else 0 := by
      have he (i : Finset.Iic (0 : ℕ)) : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)
      have hp : (∀ i : Finset.Iic 0, (r i).2 = ℓ i) ↔ (r 0).2 = ℓ 0 := by
        constructor
        · exact fun h => h ⟨0, Finset.mem_Iic.mpr le_rfl⟩
        · intro h i
          simpa only [he i] using h
      have hf : F (frestrictLe 0 (fun i => (r i).1)) = H (r 0).1 := by
        congr 1
        exact funext fun i => congrArg (fun j => (r j).1) (he i)
      simp only [hp, hf]
    have hF0 : Measurable (fun p : (Ulam → Ω) × ℕ => if p.2 = ℓ 0 then H p.1 else 0) :=
      (hH.comp measurable_fst).ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
    simp_rw [ht]
    rw [lintegral_taggedRowTrajectory_zero hξ α x hq hneg hF0,
      lintegral_rowSelectionKernel_at_index hξ α q ([], x) (ℓ 0) hH]
    have hm : Measurable fun d : Ulam → Ω =>
        daughterBirthWeight α q x (N4.driverPath hξ (d []), ζ (d [])) (ℓ 0) * H d := by
      exact ((measurable_daughterBirthWeight α q).comp
        (measurable_const.prodMk
          ((((N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime).comp
            (measurable_pi_apply [])).prodMk measurable_const))).mul hH
    let E (d : Ulam → Ω) := daughterBirthWeight α q x (N4.driverPath hξ (d []), ζ (d [])) (ℓ 0) * H d
    calc
      _ = ∫⁻ d, k * E d ∂R := by
        apply lintegral_congr
        intro d
        simp [E, k, rowSelectionDensity, daughterSelectionDensity, hx, mul_assoc]
      _ = k * ∫⁻ r, E (r 0) ∂M := by
        rw [lintegral_const_mul' _ _ hk, ← lintegral_map (show Measurable E from hm)
          (show Measurable (fun r : ℕ → Ulam → Ω => r 0) from measurable_pi_apply 0)]
        simp [M, Measure.infinitePi_map_eval]
      _ = _ := by
        congr 1
        apply lintegral_congr
        intro r
        have he (i : Finset.Iic (0 : ℕ)) : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)
        have hf : frestrictLe 0 r = fun _ => r 0 := funext fun i => congrArg r (he i)
        rw [hf]
        rfl
  | succ n ih =>
    let S (p : Finset.Iic n → Ulam → Ω) :=
      extendRowPrefix n (fun i => (p i, ℓ i))
    let A (p : Finset.Iic n → Ulam → Ω) := (rowAddress (S p) (n + 1), rowStart α x ξ ζ (S p) (n + 1))
    let G (p : (Finset.Iic n → Ulam → Ω) × (Ulam → Ω)) :=
      rowSelectionDensity hξ α q (A p.1) (p.2, ℓ (n + 1)) * F (appendRow p.1 p.2)
    let J (p : Finset.Iic n → Ulam → Ω) := ∫⁻ d, G (p, d) ∂R
    have hS : Measurable S := (measurable_extendRowPrefix n).comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).prodMk measurable_const)
    have hA : Measurable A := ((measurable_rowAddress (n + 1)).prodMk
      (measurable_rowStart hξ α x (n + 1))).comp hS
    have hG : Measurable G := ((measurable_rowSelectionDensity hξ α q).comp
      ((hA.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))).mul
        (hF.comp (measurable_appendRow n))
    have hJ : Measurable J := hG.lintegral_prod_right'
    let K (p : (Finset.Iic n → (Ulam → Ω) × ℕ) × ((Ulam → Ω) × ℕ)) :=
      if ∀ i : Finset.Iic n, (p.1 i).2 = ℓ i then
        if p.2.2 = ℓ (n + 1) then F (appendRow (fun i => (p.1 i).1) p.2.1) else 0 else 0
    have hRows : Measurable (fun p : (Finset.Iic n → (Ulam → Ω) × ℕ) × ((Ulam → Ω) × ℕ) =>
        (fun i : Finset.Iic n => (p.1 i).1, p.2.1)) :=
      (Measurable.of_eval fun i : Finset.Iic n => ((measurable_pi_apply i).comp measurable_fst).fst).prodMk
        measurable_snd.fst
    have hTest : Measurable (fun p : (Finset.Iic n → (Ulam → Ω) × ℕ) × ((Ulam → Ω) × ℕ) =>
        F (appendRow (fun i => (p.1 i).1) p.2.1)) := hF.comp ((measurable_appendRow n).comp hRows)
    have hK : Measurable K := (hTest.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
      measurable_const).ite (measurable_fst (measurableSet_prefixMatch ℓ n)) measurable_const
    have hstep (r : ℕ → (Ulam → Ω) × ℕ) :
        (if ∀ i : Finset.Iic (n + 1), (r i).2 = ℓ i then
          F (frestrictLe (n + 1) (fun i => (r i).1)) else 0) = K (frestrictLe n r, r (n + 1)) := by
      have ha := appendRow_match ℓ (frestrictLe n r) (r (n + 1))
      rw [appendRow_frestrictLe] at ha
      simp only [frestrictLe_apply] at ha
      simp only [K, ha, ite_and, frestrictLe_apply]
      rw [← appendRow_frestrictLe (fun i => (r i).1) n]
      rfl
    have hprefix (r : ℕ → (Ulam → Ω) × ℕ) (hr : ∀ i : Finset.Iic n, (r i).2 = ℓ i) :
        A (frestrictLe n (fun i => (r i).1)) = (rowAddress r (n + 1), rowStart α x ξ ζ r (n + 1)) := by
      have hp (i : ℕ) (hi : i < n + 1) : S (frestrictLe n (fun i => (r i).1)) i = r i := by
        simp [S, extendRowPrefix, Nat.le_of_lt_succ hi, frestrictLe_apply, ← hr ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hi)⟩]
      exact Prod.ext (rowAddress_congr _ hp) (rowStart_congr α x ξ ζ _ hp)
    simp_rw [hstep]
    rw [lintegral_taggedRowTrajectory_succ hξ α x hq hneg n hK]
    have hcond (r : ℕ → (Ulam → Ω) × ℕ) :
        (∫⁻ p, K (frestrictLe n r, p) ∂rowSelectionKernel hξ α q
          (rowAddress r (n + 1), rowStart α x ξ ζ r (n + 1))) =
          if ∀ i : Finset.Iic n, (r i).2 = ℓ i then J (frestrictLe n (fun i => (r i).1)) else 0 := by
      split_ifs with hr
      · have hr' : ∀ i : Finset.Iic n, (frestrictLe n r i).2 = ℓ i := hr
        simp only [K, ite_eq_left hr']
        let p₀ := frestrictLe n (fun i => (r i).1)
        let H (d : Ulam → Ω) := F (appendRow p₀ d)
        have hp₀ : Measurable (fun d : Ulam → Ω => (p₀, d)) := measurable_const.prodMk measurable_id
        have hH : Measurable H := hF.comp ((measurable_appendRow n).comp hp₀)
        change (∫⁻ p, (if p.2 = ℓ (n + 1) then H p.1 else 0) ∂rowSelectionKernel hξ α q
          (rowAddress r (n + 1), rowStart α x ξ ζ r (n + 1))) = J p₀
        rw [← hprefix r hr, lintegral_rowSelectionKernel_at_index hξ α q _ _ hH]
      · have hr' : ¬ ∀ i : Finset.Iic n, (frestrictLe n r i).2 = ℓ i := hr
        simp only [K, ite_eq_right hr', lintegral_zero]
    simp_rw [hcond]
    rw [ih hJ]
    let W (p : Finset.Iic n → Ulam → Ω) := birthWeight q (A p).2
    have hW : Measurable W := (measurable_birthWeight q).comp hA.snd
    let L (p : (Finset.Iic n → Ulam → Ω) × (Ulam → Ω)) := W p.1 * G p
    have hL : Measurable L := (hW.comp measurable_fst).mul hG
    congr 1
    have href (r : ℕ → Ulam → Ω) := hprefix (fun i => (r i, ℓ i)) (fun _ => rfl)
    calc
      _ = ∫⁻ r, ∫⁻ d, L (frestrictLe n r, d) ∂R ∂M := by
        apply lintegral_congr
        intro r
        rw [show birthWeight q (rowStart α x ξ ζ (fun i => (r i, ℓ i)) (n + 1)) = W (frestrictLe n r)
          from (congrArg (fun p : Ulam × ℝ => birthWeight q p.2) (href r)).symm]
        exact (lintegral_const_mul _ (hG.of_uncurry_left (f := fun p d => G (p, d)) (x := frestrictLe n r))).symm
      _ = ∫⁻ r, L (frestrictLe n r, r (n + 1)) ∂M := (lintegral_ordinaryRows_succ R n hL).symm
      _ = _ := by
        apply lintegral_congr
        intro r
        dsimp only [L, W, G]
        rw [href r, ← mul_assoc, birthWeight_rowStart_mul_rowSelectionDensity hξ α x q (fun i => (r i, ℓ i)),
          appendRow_frestrictLe]

end GrowthFragmentationMartingales.N20
