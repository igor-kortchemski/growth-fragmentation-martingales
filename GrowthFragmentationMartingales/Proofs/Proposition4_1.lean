/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P41.FiniteCylinder
public import GrowthFragmentationMartingales.Proofs.P41.CutLimit

/-!
# Proof of `Proposition4_1`

1. `N20.lintegral_tagged_cylinderCut` integrates the stopped tagged observable by the
   `𝒢_n` cylinder law. On each cylinder, the unique straddling ancestor gives the size test.
2. `N20.cutBirthMass_eq_cylinderCut` groups the resulting birth weights into daughter rows.
   `N20.lintegral_cutBirthMass_eq_cutLiveMass` uses the ordinary daughter mean and the mother
   restart law at the cut, retaining the entire enriched past in the test.
3. `N20.lintegral_tagged_pastThrough` removes the terminal generation cutoff by monotone
   convergence for each fixed generation truncation of the observed history.
4. `N20.eq_measure_of_truncateHistory` identifies the two weighted measures on the enriched
   history from their generation restrictions. Equality of these measures extends the identity
   to arbitrary nonnegative measurable history tests. Monotone approximation removes the
   bound on the size test and gives `proposition4_1_proof : Proposition4_1`.
-/

public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

/-- Removing the last `m` steps from the reversed address recovers the earlier ancestor. -/
theorem leafAncestor_drop (ℓ : ℕ → ℕ) (k m : ℕ) :
    (leafAncestor ℓ (k + m)).drop m = leafAncestor ℓ k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (leafAncestor ℓ ((k + m) + 1)).drop (m + 1) = leafAncestor ℓ k
    rw [leafAncestor_succ, List.drop_succ_cons, ih]

/-- On the event that the next revealed generation lies after the time cut, the tagged path
at the cut is determined by the revealed address and the cells in the preceding generations. -/
theorem taggedPath_eq_of_revealed_prefix {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {t : ℝ≥0} {n : ℕ}
    (ht : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1))) :
    let v := leafAncestor ℓ (n + 1)
    let k := sSup {i : ℕ | i ≤ n ∧ birthTime α x y ζ (v.drop (n + 1 - i)) ≤ t}
    taggedPath α x y ζ ℓ t = (cellAt α x y ζ (v.drop (n + 1 - k)) t, k) := by
  classical
  let v := leafAncestor ℓ (n + 1)
  have hb (i : ℕ) (hi : birthTime α x y ζ (leafAncestor ℓ i) ≤ t) : i ≤ n := by
    by_contra! hni
    exact (ht.trans_le (monotone_leafAncestor_birthTime hni)).not_ge hi
  have ha (i : ℕ) (hi : i ≤ n) : v.drop (n + 1 - i) = leafAncestor ℓ i := by
    have he : i + (n + 1 - i) = n + 1 := Nat.add_sub_of_le (hi.trans (Nat.le_succ n))
    simpa only [he, v] using leafAncestor_drop ℓ i (n + 1 - i)
  have hset : {i : ℕ | birthTime α x y ζ (leafAncestor ℓ i) ≤ t} =
      {i : ℕ | i ≤ n ∧ birthTime α x y ζ (v.drop (n + 1 - i)) ≤ t} := by
    ext i
    constructor
    · intro hi
      have hin := hb i hi
      exact ⟨hin, (ha i hin).symm ▸ hi⟩
    · rintro ⟨hin, hi⟩
      change birthTime α x y ζ (leafAncestor ℓ i) ≤ t
      simpa only [ha i hin] using hi
  have hk : taggedGen α x y ζ ℓ t ≤ n :=
    csSup_le ⟨0, by simp [leafAncestor, birthTime]⟩ hb
  have hlt : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ :=
    ht.trans_le (le_iSup (fun i => birthTime α x y ζ (leafAncestor ℓ i)) (n + 1))
  have hg : taggedGen α x y ζ ℓ t = sSup {i : ℕ | i ≤ n ∧ birthTime α x y ζ (v.drop (n + 1 - i)) ≤ t} :=
    congrArg sSup hset
  let k := sSup {i : ℕ | i ≤ n ∧ birthTime α x y ζ (v.drop (n + 1 - i)) ≤ t}
  change taggedPath α x y ζ ℓ t = (cellAt α x y ζ (v.drop (n + 1 - k)) t, k)
  have he : taggedGen α x y ζ ℓ t = k := hg
  rw [← he, ha _ hk, taggedPath, ite_eq_left hlt]

end GrowthFragmentationMartingales.N20

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The cut identity for bounded size tests extends from the truncated histories to the
whole enriched sigma-field by equality of the two measures on histories. -/
theorem lintegral_tagged_enrichedPast_bounded (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hfC : ∀ z, f z ≤ C) {B : Ω → ℝ≥0∞} (hB : Measurable[enrichedFiltration α x ξ ζ t] B) :
    ENNReal.ofReal (x ^ q) * (∫⁻ p, taggedSizeTest α x ξ ζ t f p * B p.1 ∂P) =
      ∫⁻ w, (∑' u, cellMassTest α x q ξ ζ t f u w) * B w ∂μ := by
  let Hp := enrichedPast α x ξ ζ t
  let F := taggedSizeTest α x ξ ζ t f
  let G (w : Ω) := ∑' u, cellMassTest α x q ξ ζ t f u w
  let a := ENNReal.ofReal (x ^ q)
  let L := (P.withDensity F).map (Hp ∘ Prod.fst)
  let R := (μ.withDensity G).map Hp
  let := isProbabilityMeasure_of_tilted h hx hq hneg hP
  have hHp : Measurable Hp := Measurable.of_eval fun s : Iic t =>
    (measurable_enrichedPop h α x).eval (a := (s : ℝ≥0))
  have hF : Measurable F := measurable_taggedSizeTest h α x t hf
  have hG : Measurable G := Measurable.tsum (measurable_cellMassTest h α x q t hf)
  have hL (S : Set (EnrichedHistory t)) (hS : MeasurableSet S) :
      L S = ∫⁻ p in Prod.fst ⁻¹' (Hp ⁻¹' S), F p ∂P := by
    rw [Measure.map_apply (hHp.comp measurable_fst) hS, withDensity_apply _ ((hHp.comp measurable_fst) hS)]
    rfl
  have hR (S : Set (EnrichedHistory t)) (hS : MeasurableSet S) :
      R S = ∫⁻ w in Hp ⁻¹' S, G w ∂μ := by
    rw [Measure.map_apply hHp hS, withDensity_apply _ (hHp hS)]
  have hLfin : L univ ≠ ⊤ := by
    rw [hL univ MeasurableSet.univ, preimage_univ, preimage_univ, Measure.restrict_univ]
    apply ne_top_of_le_ne_top hC
    simpa using (lintegral_mono (μ := P) (g := fun _ => C) fun p => by
      change liveTest f _ ≤ C
      unfold liveTest
      split_ifs
      · exact hfC _
      · exact zero_le)
  have he : a • L = R := by
    apply eq_measure_of_truncateHistory
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfin
    · intro n S hS
      have hm := (measurable_truncateHistory t n) hS
      rw [Measure.smul_apply, smul_eq_mul, hL _ hm, hR _ hm]
      change a * (∫⁻ p in Prod.fst ⁻¹' (pastThrough α x ξ ζ t n ⁻¹' S), F p ∂P) =
        ∫⁻ w in pastThrough α x ξ ζ t n ⁻¹' S, G w ∂μ
      rw [lintegral_tagged_pastThrough h hx hq hneg hP t n hf hS, ← mul_assoc, Real.rpow_neg hx.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx q)]
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  rw [enrichedFiltration_eq_comap_past] at hB
  obtain ⟨K, hK, hBK⟩ := hB.exists_eq_measurable_comp
  change B = K ∘ Hp at hBK
  have hleft : (∫⁻ p, F p * B p.1 ∂P) = ∫⁻ H, K H ∂L := by
    have hK' : Measurable fun p : Ω × (ℕ → ℕ) => K (Hp p.1) := hK.comp (hHp.comp measurable_fst)
    rw [lintegral_map hK (hHp.comp measurable_fst)]
    change _ = ∫⁻ p, K (Hp p.1) ∂P.withDensity F
    rw [lintegral_withDensity_eq_lintegral_mul _ hF hK']
    simp [hBK, Function.comp_def]
  have hright : (∫⁻ w, G w * B w ∂μ) = ∫⁻ H, K H ∂R := by
    have hK' : Measurable fun w => K (Hp w) := hK.comp hHp
    rw [lintegral_map hK hHp, lintegral_withDensity_eq_lintegral_mul _ hG hK']
    simp [hBK, Function.comp_def]
  change a * (∫⁻ p, F p * B p.1 ∂P) = ∫⁻ w, G w * B w ∂μ
  rw [hleft, hright, ← he, lintegral_smul_measure, smul_eq_mul]

/-- Nonnegative measurable size tests are increasing suprema of bounded tests. -/
theorem lintegral_tagged_enrichedPast (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {B : Ω → ℝ≥0∞} (hB : Measurable[enrichedFiltration α x ξ ζ t] B) :
    ENNReal.ofReal (x ^ q) * (∫⁻ p, taggedSizeTest α x ξ ζ t f p * B p.1 ∂P) =
      ∫⁻ w, (∑' u, cellMassTest α x q ξ ζ t f u w) * B w ∂μ := by
  let f' (n : ℕ) (z : ℝ) := min (f z) n
  have hf' (n : ℕ) : Measurable (f' n) := hf.min measurable_const
  have hmono : Monotone f' := fun n m hnm z => min_le_min_left _ (Nat.cast_le.mpr hnm)
  have hlim (z : ℝ) : (⨆ n, liveTest (f' n) z) = liveTest f z := by
    by_cases hz : 0 < z
    · simp only [liveTest, hz, ite_true, f']
      apply le_antisymm (iSup_le fun n => inf_le_left)
      apply le_of_forall_lt_imp_le_of_dense
      intro y hy
      have hy' : y < ⨆ n : ℕ, (n : ℝ≥0∞) := by rw [ENNReal.iSup_natCast]; exact hy.trans_le le_top
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hy'
      exact le_iSup_of_le n (le_inf hy.le hn.le)
    · simp [liveTest, hz]
  have htest (n m : ℕ) (hnm : n ≤ m) (z : ℝ) : liveTest (f' n) z ≤ liveTest (f' m) z := by
    by_cases hz : 0 < z
    · simp only [liveTest, hz, ite_true]; exact hmono hnm z
    · simp [liveTest, hz]
  have hBa := hB.mono (enrichedFiltration_le h α x t) le_rfl
  let F (n : ℕ) (p : Ω × (ℕ → ℕ)) := taggedSizeTest α x ξ ζ t (f' n) p * B p.1
  let G (n : ℕ) (w : Ω) := (∑' u, cellMassTest α x q ξ ζ t (f' n) u w) * B w
  have hF (n : ℕ) : Measurable (F n) := (measurable_taggedSizeTest h α x t (hf' n)).fun_mul
    (hBa.comp measurable_fst)
  have hG (n : ℕ) : Measurable (G n) :=
    (Measurable.tsum (measurable_cellMassTest h α x q t (hf' n))).fun_mul hBa
  have hFm : Monotone F := fun _ _ hnm p => mul_le_mul' (htest _ _ hnm _) le_rfl
  have hCellMon (w : Ω) (u : Ulam) : Monotone (fun n => cellMassTest α x q ξ ζ t (f' n) u w) :=
    fun _ _ hnm => mul_le_mul' (htest _ _ hnm _) le_rfl
  have hGm : Monotone G := fun _ _ hnm w =>
    mul_le_mul' (ENNReal.tsum_le_tsum fun u => hCellMon w u hnm) le_rfl
  have hFlim (p : Ω × (ℕ → ℕ)) : (⨆ n, F n p) = taggedSizeTest α x ξ ζ t f p * B p.1 := by
    simp only [F, taggedSizeTest, ← ENNReal.iSup_mul, hlim]
  have hGlim (w : Ω) : (⨆ n, G n w) = (∑' u, cellMassTest α x q ξ ζ t f u w) * B w := by
    simp only [G, ← ENNReal.iSup_mul]
    congr 1
    have he (u : Ulam) : (⨆ n, cellMassTest α x q ξ ζ t (f' n) u w) = cellMassTest α x q ξ ζ t f u w := by
      simp only [cellMassTest, ← ENNReal.iSup_mul, hlim]
    rw [← show (∑' u, ⨆ n, cellMassTest α x q ξ ζ t (f' n) u w) = _ from tsum_congr he]
    exact iSup_tsum_monotone _ (hCellMon w)
  simp_rw [← hFlim, ← hGlim, lintegral_iSup hF hFm, lintegral_iSup hG hGm, ENNReal.mul_iSup]
  congr 1
  funext n
  exact lintegral_tagged_enrichedPast_bounded h hx hq hneg hP t (hf' n)
    (ENNReal.natCast_ne_top n) (fun _ => min_le_right _ _) hB

end GrowthFragmentationMartingales.N20

namespace GrowthFragmentationMartingales

/-- Proposition 4.1 (`P2`). -/
theorem proposition4_1_proof : Proposition4_1 := by
  classical
  intro c q α x hc hx Ω mΩ μ ξ ζ h P hP t f hf B hB
  have hq : c.IsRoot q := ⟨hc.2.1.le, hc.2.2.2.1⟩
  have he := N20.lintegral_tagged_enrichedPast h hx hq hc.1 hP t hf hB
  have hsum (w : Ω) :
      (∑' u, N20.cellMassTest α x q ξ ζ t f u w) = ∑' u : Ulam,
        if 0 < cellAt α x (ξ w) (ζ w) u t then
          ENNReal.ofReal (cellAt α x (ξ w) (ζ w) u t ^ q) * f (cellAt α x (ξ w) (ζ w) u t)
        else 0 := by
    apply tsum_congr
    intro u
    simp only [N20.cellMassTest, N20.liveTest, N20.birthWeight]
    split_ifs <;> simp [mul_comm]
  simpa only [N20.taggedSizeTest, N20.liveTest, hsum] using he

end GrowthFragmentationMartingales
