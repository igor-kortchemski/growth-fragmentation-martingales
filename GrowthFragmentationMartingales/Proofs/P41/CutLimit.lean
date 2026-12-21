/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.CutIntegral
public import GrowthFragmentationMartingales.Proofs.P41.CutCylinderMass
public import GrowthFragmentationMartingales.Proofs.P41.HistoryLimit

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace GrowthFragmentationMartingales.N20

open N6

local instance instMeasurableSpaceUlamCutLimit : MeasurableSpace Ulam := ⊤
local instance instMeasurableSingletonClassUlamCutLimit : MeasurableSingletonClass Ulam := ⟨fun _ => trivial⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem genFiltration_mono (α x : ℝ) : Monotone (genFiltration α x ξ ζ) := by
  intro n m hnm
  apply iSup₂_le
  intro u hu
  exact le_iSup_of_le u (le_iSup_of_le (hu.trans hnm) le_rfl)

/-- The probability normalization of a tilted law follows from the first generation mean. -/
theorem isProbabilityMeasure_of_tilted (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P) : IsProbabilityMeasure P := by
  constructor
  have he := lintegral_tagGen h hP (n := 0) (F := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul] at he
  have hmean : (∫⁻ w, genMartingale α x (ξ w) (ζ w) q 0 ∂μ) = ENNReal.ofReal (x ^ q) := by
    have hb (v : Ulam) := ae_birthWeight_cell_zero h α x q v
    calc
      _ = ∫⁻ w, generationBirthMass α x q (drivingArray h w) 1 ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_all_iff.mpr hb] with w hw
        apply tsum_congr
        intro v
        exact hw v
      _ = ∫⁻ D, generationBirthMass α x q D 1 ∂μ.map (drivingArray h) := by
        have hm : Measurable (fun D => generationBirthMass α x q D 1) :=
          measurable_generationBirthMass measurable_const measurable_id α q 1
        exact (lintegral_map hm (measurable_drivingArray h)).symm
      _ = _ := by rw [lintegral_generationBirthMass h hq hneg, birthWeight, ite_eq_left hx]
  rw [hmean, Real.rpow_neg hx.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx q),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne' ENNReal.ofReal_ne_top] at he
  exact he

noncomputable def taggedSizeTest (α x : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) (f : ℝ → ℝ≥0∞) (p : Ω × (ℕ → ℕ)) : ℝ≥0∞ :=
  liveTest f (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1

noncomputable def cellMassTest (α x q : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (t : ℝ≥0) (f : ℝ → ℝ≥0∞) (u : Ulam) (w : Ω) : ℝ≥0∞ :=
  let z := cellAt α x (ξ w) (ζ w) u t
  liveTest f z * birthWeight q z

theorem measurable_taggedSizeTest (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (taggedSizeTest α x ξ ζ t f) :=
  (measurable_liveTest hf).comp ((N21.measurable_taggedPath h).eval (a := t)).fst

theorem measurable_cellMassTest (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (u : Ulam) : Measurable (cellMassTest α x q ξ ζ t f u) :=
  ((measurable_liveTest hf).comp (measurable_cellAt h α x u t)).fun_mul
    ((measurable_birthWeight q).comp (measurable_cellAt h α x u t))

/-- At each finite depth the cylinder law and the cut identity give the population sum
through the preceding generation, with the same test of the history. -/
theorem lintegral_cut_test (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    (t : ℝ≥0) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {B : Set (EnrichedHistory t)} (hB : MeasurableSet B)
    (hgen : MeasurableSet[genFiltration α x ξ ζ n] (enrichedPast α x ξ ζ t ⁻¹' B)) :
    let A := enrichedPast α x ξ ζ t ⁻¹' B
    (∫⁻ p in Prod.fst ⁻¹' A,
        if (t : ℝ≥0∞) < birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 (n + 1)) then
          taggedSizeTest α x ξ ζ t f p else 0 ∂P) =
      ENNReal.ofReal (x ^ (-q)) * ∫⁻ w in A, ∑' u : Ulam,
        if u.length ≤ n then cellMassTest α x q ξ ζ t f u w else 0 ∂μ := by
  classical
  let A := enrichedPast α x ξ ζ t ⁻¹' B
  have hA := genFiltration_le h α x n A hgen
  have he := lintegral_tagged_cylinderCut h hP t n hf
    (B := A.indicator 1) (measurable_const.indicator hgen)
  let T (p : Ω × (ℕ → ℕ)) := if (t : ℝ≥0∞) < birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 (n + 1))
    then taggedSizeTest α x ξ ζ t f p else 0
  change (∫⁻ p in Prod.fst ⁻¹' A, T p ∂P) = _
  have heL : (∫⁻ p in Prod.fst ⁻¹' A, T p ∂P) = ∫⁻ p, T p * A.indicator 1 p.1 ∂P := by
    rw [← lintegral_indicator (measurable_fst hA)]
    exact lintegral_congr fun p => by simp [indicator_apply]
  rw [heL]
  simp only [T, taggedSizeTest]
  rw [he]
  congr 1
  let D := drivingArray h
  have hPast : Measurable (arrayPast α x t) := measurable_arrayPast α x t
  have hD := measurable_drivingArray h
  calc
    _ = ∫⁻ w, cutBirthMass α q f (n + 1) x t (D w) * A.indicator 1 w ∂μ := by
      apply lintegral_congr
      intro w
      exact congrArg (· * A.indicator 1 w) (cutBirthMass_eq_cylinderCut α x q f n (D w) t).symm
    _ = ∫⁻ w in A, cutBirthMass α q f (n + 1) x t (D w) ∂μ := by
      rw [← lintegral_indicator hA]
      exact lintegral_congr fun w => by simp [indicator_apply]
    _ = ∫⁻ U in arrayPast α x t ⁻¹' B, cutBirthMass α q f (n + 1) x t U ∂μ.map D := by
      exact (setLIntegral_map (hPast hB)
        (measurable_cutBirthMass measurable_const measurable_const measurable_id α q hf _) hD).symm
    _ = ∫⁻ U in arrayPast α x t ⁻¹' B, cutLiveMass α q f (n + 1) x t U ∂μ.map D :=
      lintegral_cutBirthMass_eq_cutLiveMass h hq hneg α hf (n + 1) hx t hB
    _ = ∫⁻ w in A, cutLiveMass α q f (n + 1) x t (D w) ∂μ :=
      setLIntegral_map (hPast hB) (measurable_cutLiveMass measurable_const measurable_const measurable_id α q hf _) hD
    _ = _ := by
      apply lintegral_congr
      intro w
      simpa only [Nat.lt_succ_iff, cellMassTest, D, drivingArray, N4.driverPath] using cutLiveMass_eq_tsum α x q f (n + 1) (D w) t

/-- Remove the tag and population cutoffs while the history observation has a fixed
generation cutoff. -/
theorem lintegral_tagged_pastThrough (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    (t : ℝ≥0) (k : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {B : Set (EnrichedHistory t)} (hB : MeasurableSet B) :
    (∫⁻ p in Prod.fst ⁻¹' (pastThrough α x ξ ζ t k ⁻¹' B), taggedSizeTest α x ξ ζ t f p ∂P) =
      ENNReal.ofReal (x ^ (-q)) * ∫⁻ w in pastThrough α x ξ ζ t k ⁻¹' B,
        ∑' u : Ulam, cellMassTest α x q ξ ζ t f u w ∂μ := by
  classical
  let A := pastThrough α x ξ ζ t k ⁻¹' B
  let F (i : ℕ) (p : Ω × (ℕ → ℕ)) :=
    if (t : ℝ≥0∞) < birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 (i + k + 1)) then
      taggedSizeTest α x ξ ζ t f p else 0
  let G (i : ℕ) (w : Ω) := ∑' u : Ulam, if u.length ≤ i + k then cellMassTest α x q ξ ζ t f u w else 0
  have hFm : Monotone F := by
    intro i j hij p
    by_cases hi : (t : ℝ≥0∞) < birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 (i + k + 1))
    · have hj := hi.trans_le (monotone_leafAncestor_birthTime (by omega : i + k + 1 ≤ j + k + 1))
      simp [F, hi, hj]
    · simp [F, hi]
  have hGm : Monotone G := by
    intro i j hij w
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hi : u.length ≤ i + k
    · have hj : u.length ≤ j + k := by omega
      simp [hi, hj]
    · simp [hi]
  have hF (i : ℕ) : Measurable (F i) := by
    have hb : Measurable (fun p : Ulam × Ω => birthTime α x (ξ p.2) (ζ p.2) p.1) :=
      measurable_from_prod_countable_right (fun u => measurable_birthTime h α x u)
    have hp : Measurable (fun p : Ω × (ℕ → ℕ) => (leafAncestor p.2 (i + k + 1), p.1)) :=
      ((measurable_leafAncestor (i + k + 1)).comp measurable_snd).prodMk measurable_fst
    exact (measurable_taggedSizeTest h α x t hf).ite
      (measurableSet_lt measurable_const (hb.comp hp)) measurable_const
  have hG (i : ℕ) : Measurable (G i) := Measurable.tsum fun u => by
    by_cases hu : u.length ≤ i + k
    · simpa only [hu, ite_true] using measurable_cellMassTest h α x q t hf u
    · simp [hu]
  have hFlim (p : Ω × (ℕ → ℕ)) : (⨆ i, F i p) = taggedSizeTest α x ξ ζ t f p := by
    apply le_antisymm (iSup_le (fun i => by
      unfold F
      split_ifs <;> simp))
    by_cases hp : (t : ℝ≥0∞) < leafBirthTime α x (ξ p.1) (ζ p.1) p.2
    · obtain ⟨n, hn, _⟩ := existsUnique_taggedInterval hp
      have he := hn.2.trans_le (monotone_leafAncestor_birthTime (Nat.le_add_right (n + 1) k))
      have hn' : (t : ℝ≥0∞) < birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 (n + k + 1)) := by
        simpa only [Nat.add_right_comm n 1 k] using he
      exact le_trans (by simp [F, hn']) (le_iSup (fun i => F i p) n)
    · simp [taggedSizeTest, taggedPath, hp, liveTest]
  have hGlim (w : Ω) : (⨆ i, G i w) = ∑' u, cellMassTest α x q ξ ζ t f u w := by
    apply le_antisymm
    · exact iSup_le fun i => ENNReal.tsum_le_tsum fun u => by split_ifs <;> simp
    · rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro s
      let i := s.sup List.length
      refine le_trans ?_ (le_iSup (fun i => G i w) i)
      rw [show (∑ u ∈ s, cellMassTest α x q ξ ζ t f u w) =
        ∑ u ∈ s, if u.length ≤ i + k then cellMassTest α x q ξ ζ t f u w else 0 from
        Finset.sum_congr rfl fun u hu => (ite_eq_left ((Finset.le_sup hu).trans (Nat.le_add_right _ _))).symm]
      exact ENNReal.sum_le_tsum _
  have hCut (i : ℕ) : (∫⁻ p in Prod.fst ⁻¹' A, F i p ∂P) =
      ENNReal.ofReal (x ^ (-q)) * ∫⁻ w in A, G i w ∂μ := by
    have hm : MeasurableSet[genFiltration α x ξ ζ (i + k)] A :=
      genFiltration_mono α x (Nat.le_add_left k i) A ((measurable_pastThrough_generation h t k) hB)
    exact lintegral_cut_test h hx hq hneg hP t (i + k) hf ((measurable_truncateHistory t k) hB) hm
  change (∫⁻ p in Prod.fst ⁻¹' A, taggedSizeTest α x ξ ζ t f p ∂P) = _
  conv_lhs => rw [show taggedSizeTest α x ξ ζ t f = fun p => ⨆ i, F i p from funext (fun p => (hFlim p).symm)]
  rw [lintegral_iSup hF hFm]
  simp_rw [hCut, ← ENNReal.mul_iSup, ← lintegral_iSup hG hGm, hGlim]
  rfl

end GrowthFragmentationMartingales.N20
