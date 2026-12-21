/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperClassification
public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import GrowthFragmentationMartingales.Proofs.P52.Exponent
public import GrowthFragmentationMartingales.Proofs.ExistsShift

public section

open Set

namespace GrowthFragmentationMartingales.P52

/-- The β̂ = 1 characteristics for the positive stable conditioning in prop:hyper. -/
noncomputable def upperHyperCharacteristics {γ h : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) : Characteristics :=
  hyperCharacteristics (β := 1) zero_lt_one hγ hh

private theorem eq_of_psi_on_positive_interval {c d : Characteristics} {r : ℝ} (hr : 0 < r)
    {F : ℝ → ℝ} (hc : ∀ q ∈ Ioo 0 r, c.Psi q = (F q : EReal))
    (hd : ∀ q ∈ Ioo 0 r, d.Psi q = (F q : EReal)) : c = d := by
  apply T51.psi_eqOn_injective c d (a := r / 2) (b := r) (by linarith) (by linarith)
  · intro q hq
    rw [hc _ ⟨by linarith [hq.1], hq.2⟩]
    exact EReal.coe_ne_top _
  · intro q hq
    have hq' : q ∈ Ioo 0 r := ⟨by linarith [hq.1], hq.2⟩
    rw [hc _ hq', hd _ hq']

/-- The positive stable conditioning may be proved for the explicit reconstructed
characteristics. Exponent uniqueness transfers the resulting process law to the input. -/
theorem eq_upperHyperCharacteristics {c : Characteristics} {γ h : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hΨ : ∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi 1 γ h q : EReal)) :
    c = upperHyperCharacteristics hγ hh :=
  eq_of_psi_on_positive_interval hγ.1 hΨ fun _ hq => hyperCharacteristics_psi zero_lt_one hγ hh hq

private theorem exists_spines_of_kappaTheta {θ : ℝ} (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2))
    {cL : Characteristics} (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)) :
    ∃ cp cm : Characteristics, cp.IsShiftOf cL (θ + 3 / 2) ∧ cm.IsShiftOf cL (θ + 1 / 2) := by
  obtain ⟨hu, hl⟩ := roots_of_kappaTheta hθ.1 hκ
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc ω (ω + r), cL.kappa q ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro q hq
    rw [hκ _ ⟨lt_of_lt_of_le hω.1 hq.1, by linarith [hq.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1
    (hfinite ⟨by linarith, by linarith [hθ.1]⟩)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1
    (hfinite ⟨by linarith, by linarith [hθ.1]⟩)
  exact ⟨cp, cm, hp, hm⟩

/-- The remaining stable identification on the lower spine can use the Gamma quotient
on the positive moment interval. -/
@[expose] noncomputable def lowerSpineExponent (θ q : ℝ) : ℝ :=
  -(Real.Gamma (θ + 1 / 2 - q) / Real.Gamma (1 - q)) *
    (Real.Gamma (1 / 2 + q) / Real.Gamma q)

/-- Proposition 5.2 is equivalent to the two stable process identifications on
characteristics specified by their exponents. The process obligations use the
finite-dimensional identity in IsHTransform, including a common time constant
for the two spines. -/
theorem proposition5_2_iff_stable_identifications :
    Proposition5_2 ↔
      (∀ γ h : ℝ, ∀ hγ : γ ∈ Ioo (0 : ℝ) 1, ∀ hh : h ∈ Ioo (0 : ℝ) 1,
        h ≤ 1 / 2 → (upperHyperCharacteristics hγ hh).IsLampertiStable (γ + h) (γ / (γ + h)) h) ∧
      (∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∃ (C : ℝ) (cp cm : Characteristics), 0 < C ∧
        (∀ q ∈ Ioo 0 (θ - 1 / 2), cp.Psi q = (hyperPhi 1 (θ - 1 / 2) (1 / 2) q : EReal)) ∧
        (∀ q ∈ Ioo 0 (θ + 1 / 2), cm.Psi q = (lowerSpineExponent θ q : EReal)) ∧
        cp.IsLampertiStableWith θ (1 - 1 / (2 * θ)) (1 / 2) C ∧
        cm.IsLampertiStableWith θ (1 - 1 / (2 * θ)) (-1 / 2) C) := by
  constructor
  · intro h
    constructor
    · intro γ h' hγ hh hhalf
      have hexp : ∀ q ∈ Ioo 0 γ,
          (upperHyperCharacteristics hγ hh).Psi q = (hyperPhi 1 γ h' q : EReal) :=
        fun _ hq => hyperCharacteristics_psi zero_lt_one hγ hh hq
      exact ((h.1 1 γ h' zero_lt_one hγ hh _ rfl hexp).2 rfl hhalf).2
    · intro θ hθ
      obtain ⟨cL, _, _, hκ, _, _, hstable⟩ := h.2 θ hθ
      obtain ⟨cp, cm, hp, hm⟩ := exists_spines_of_kappaTheta hθ hκ
      obtain ⟨C, hC, hplus, hminus⟩ := hstable cp cm hp hm
      exact ⟨C, cp, cm, hC, fun _ hq => psi_upper_shift hκ hp hq,
        fun _ hq => psi_lower_shift hκ hm hq, hplus, hminus⟩
  · rintro ⟨hplus, hspines⟩
    constructor
    · intro β γ h hβ hγ hh c _ hΨ
      obtain ⟨hrep, hdata⟩ := hyper_classification hβ hγ hh hΨ
      refine ⟨hrep, ?_⟩
      rintro rfl hhalf
      refine ⟨?_, ?_⟩
      · intro w cL hw hL
        exact hdata w cL hw hL
      · rw [eq_upperHyperCharacteristics hγ hh hΨ]
        exact hplus γ h hγ hh hhalf
    · intro θ hθ
      obtain ⟨cL, hL, hadm, hroot⟩ := exists_admissible_kappaTheta_cell hθ
      obtain ⟨hk, hs, hκ⟩ := hL
      refine ⟨cL, hk, hs, hκ, hadm, hroot, ?_⟩
      intro cp cm hp hm
      obtain ⟨C, dp, dm, hC, hdp, hdm, hstablep, hstablem⟩ := hspines θ hθ
      have hep : cp = dp := eq_of_psi_on_positive_interval (by linarith [hθ.1])
        (fun _ hq => psi_upper_shift hκ hp hq) hdp
      have hem : cm = dm := eq_of_psi_on_positive_interval (by linarith [hθ.1])
        (fun _ hq => psi_lower_shift hκ hm hq) hdm
      exact ⟨C, hC, hep ▸ hstablep, hem ▸ hstablem⟩

end GrowthFragmentationMartingales.P52
