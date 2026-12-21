/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Consistency
public import GrowthFragmentationMartingales.Proofs.P41.CutIntegral
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N5 N6 N20

private theorem motherPath_pos_before_daughter {α x : ℝ} (d : KilledDriver)
    {t : ℝ≥0} {j : ℕ} (ht : (t : ℝ≥0∞) < negJumpTime (motherPath α x d) j)
    (hf : negJumpTime (motherPath α x d) j ≠ ⊤) : 0 < motherPath α x d t := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hf
  have hts : t < s := ENNReal.coe_lt_coe.mp (by simpa only [negJumpTime_of_rank hs] using ht)
  have hspos : 0 < motherPath α x d s := by
    by_contra! h
    have he := hs.1
    simp [negJump, h.not_gt] at he
  have hx : 0 < x := by
    by_contra h
    simp [motherPath, cellProcess, h] at hspos
  exact (cellProcess_pos_iff d.1.2 hx t).mpr <|
    (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hts.le (show 0 ≤ clockScale α x from zero_le))).trans_lt
      ((cellProcess_pos_iff d.1.2 hx s).mp hspos)

/-- The cut test with size test one retains exactly the birth weights whose birth time is after
`t`. An unrealized daughter has zero descendants. -/
theorem cutBirthMass_one_eq_unborn (α q x : ℝ) (t : ℝ≥0) (D : DrivingArray) (n : ℕ) :
    cutBirthMass α q (fun _ => 1) n x t D =
      ∑' u : {u : Ulam // u.length = n},
        if (t : ℝ≥0∞) < birthTime α x (fun v => (D v).1.1) (fun v => (D v).2) u then
          birthWeight q (initialSize α x (fun v => (D v).1.1) (fun v => (D v).2) u) else 0 := by
  classical
  induction n generalizing x t D with
  | zero =>
    simp only [cutBirthMass]
    calc
      _ = ∑' _ : {u : Ulam // u.length = 0}, (0 : ℝ≥0∞) := tsum_zero.symm
      _ = _ := tsum_congr fun u => by
        have hu := List.length_eq_zero_iff.mp u.property
        simp [hu, birthTime]
  | succ n ih =>
    let y (v : Ulam) := (D v).1.1
    let l (v : Ulam) := (D v).2
    let X := motherPath α x (D [])
    let b (j : ℕ) := negJumpTime X j
    let z (j : ℕ) := negJumpSize X j
    let E (j : ℕ) (u : Ulam) := D (u ++ [j])
    let a (j : ℕ) := t - (b j).toNNReal
    let F (u : Ulam) := if (t : ℝ≥0∞) < birthTime α x y l u then
      birthWeight q (initialSize α x y l u) else 0
    change liveTest (fun _ => 1) (X t) * (∑' j, if (t : ℝ≥0∞) < b j then
      generationBirthMass α (z j) q (E j) n else 0) +
      (∑' j, if b j ≤ (t : ℝ≥0∞) then cutBirthMass α q (fun _ => 1) n (z j) (a j) (E j) else 0) =
      ∑' u : {u : Ulam // u.length = n + 1}, F u
    rw [tsum_generation_succ n F, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    have he (u : Ulam) : birthTime α x y l (u ++ [j]) = b j +
        birthTime α (z j) (fun u => (E j u).1.1) (fun u => (E j u).2) u := by
      rw [birthTime_subtree]
      simp only [birthTime, zero_add]
      rfl
    have hz (u : Ulam) : initialSize α x y l (u ++ [j]) =
        initialSize α (z j) (fun u => (E j u).1.1) (fun u => (E j u).2) u :=
      initialSize_subtree α x y l [j] u
    by_cases hj : (t : ℝ≥0∞) < b j
    · have hju (u : Ulam) : (t : ℝ≥0∞) < birthTime α x y l (u ++ [j]) :=
        hj.trans_le (he u ▸ le_self_add)
      simp only [hj, ite_true, hj.not_ge, ite_false, add_zero, F, hju, hz]
      change liveTest (fun _ => 1) (X t) * generationBirthMass α (z j) q (E j) n =
        generationBirthMass α (z j) q (E j) n
      by_cases hfin : b j = ⊤
      · have hnone : ¬∃ s, IsRankedNegJump X j s := fun ⟨s, hs⟩ =>
          ENNReal.coe_ne_top ((negJumpTime_of_rank hs).symm.trans hfin)
        have hz0 : z j = 0 := negJumpSize_eq_zero_of_unranked hnone
        rw [hz0, generationBirthMass_eq_mul α q (le_refl 0)]
        simp [birthWeight]
      · have hpos : 0 < X t := motherPath_pos_before_daughter (D []) hj hfin
        rw [liveTest, ite_eq_left hpos, one_mul]
    · have hbt : b j ≤ (t : ℝ≥0∞) := le_of_not_gt hj
      have hf : b j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hbt
      have hcoe : (b j).toNNReal ≤ t := ENNReal.coe_le_coe.mp
        (by simpa only [ENNReal.coe_toNNReal hf] using hbt)
      have ht' : b j + (a j : ℝ≥0∞) = t := by
        rw [← ENNReal.coe_toNNReal hf, ← ENNReal.coe_add]
        exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (add_tsub_cancel_of_le hcoe)
      have hju (u : Ulam) : (t : ℝ≥0∞) < birthTime α x y l (u ++ [j]) ↔
          (a j : ℝ≥0∞) < birthTime α (z j) (fun u => (E j u).1.1) (fun u => (E j u).2) u := by
        rw [he, ← ht', ENNReal.add_lt_add_iff_left hf]
      simp only [hj, ite_false, mul_zero, hbt, ite_true, zero_add, F, hju, hz]
      exact ih (z j) (a j) (E j)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The expected weight of unborn cells at depth `n`, tested on any measurable event in the
entire enriched past, equals the living weight at depths below `n`. -/
theorem setLIntegral_unborn_eq_live (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) (n : ℕ)
    {s : Set Ω} (hs : MeasurableSet[enrichedFiltration α x ξ ζ t] s) :
    (∫⁻ w in s, ∑' u : {u : Ulam // u.length = n},
      if (t : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) u then birthWeight q (cell α x (ξ w) (ζ w) u 0)
      else 0 ∂μ) = ∫⁻ w in s, ∑' v : Ulam, if v.length < n then
        birthWeight q (cellAt α x (ξ w) (ζ w) v t) else 0 ∂μ := by
  rw [enrichedFiltration_eq_comap_past] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  let D := drivingArray h
  have hD := measurable_drivingArray h
  have hcut : (∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B,
      cutBirthMass α q (fun _ => 1) n x t (D w) ∂μ) =
      ∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B, cutLiveMass α q (fun _ => 1) n x t (D w) ∂μ := by
    have hPast : MeasurableSet (arrayPast α x t ⁻¹' B) := measurable_arrayPast α x t hB
    calc
      _ = ∫⁻ U in arrayPast α x t ⁻¹' B, cutBirthMass α q (fun _ => 1) n x t U ∂μ.map D :=
        (setLIntegral_map hPast
          (measurable_cutBirthMass measurable_const measurable_const measurable_id α q measurable_const n) hD).symm
      _ = ∫⁻ U in arrayPast α x t ⁻¹' B, cutLiveMass α q (fun _ => 1) n x t U ∂μ.map D :=
        lintegral_cutBirthMass_eq_cutLiveMass h hq hneg α measurable_const n hx t hB
      _ = _ := setLIntegral_map hPast
        (measurable_cutLiveMass measurable_const measurable_const measurable_id α q measurable_const n) hD
  refine (lintegral_congr_ae ?_).trans (hcut.trans (lintegral_congr fun w => ?_))
  · apply ae_restrict_of_ae
    filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x q)] with w hw
    rw [cutBirthMass_one_eq_unborn]
    exact tsum_congr fun u => by rw [hw u.val]; rfl
  · rw [cutLiveMass_eq_tsum]
    apply tsum_congr
    intro v
    by_cases hn : v.length < n
    · simp only [hn, ite_true]
      change liveTest (fun _ => 1) (cellAt α x (ξ w) (ζ w) v t) *
        birthWeight q (cellAt α x (ξ w) (ζ w) v t) = _
      by_cases hp : 0 < cellAt α x (ξ w) (ζ w) v t <;> simp [liveTest, birthWeight, hp]
    · simp [hn]

/-- The living weight through finite generations increases to the full population weight. -/
theorem tendsto_tsum_live_cut (g : Ulam → ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∑' v : Ulam, if v.length < n then g v else 0) atTop (𝓝 (∑' v, g v)) := by
  let f (n : ℕ) := ∑' v : Ulam, if v.length < n then g v else 0
  have hm : Monotone f := by
    intro n m hnm
    exact ENNReal.tsum_le_tsum fun v => by
      by_cases h : v.length < n
      · simp [h, h.trans_le hnm]
      · simp [h]
  have he : (⨆ n, f n) = ∑' v, g v := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.tsum_le_tsum fun v => by split_ifs <;> simp
    · rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro s
      let n := s.sup List.length + 1
      refine le_trans ?_ (le_iSup f n)
      have hsum : (∑ v ∈ s, g v) = ∑ v ∈ s, if v.length < n then g v else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hv))]
      exact hsum.trans_le (ENNReal.sum_le_tsum s)
  exact he ▸ tendsto_atTop_iSup hm

/-- The generation-`n` birth weight still unborn at the cut. -/
@[expose] noncomputable def unbornBirthMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n}, if (t : ℝ≥0∞) < birthTime α x y l u then
    birthWeight q (cell α x y l u 0) else 0

/-- The sum of living weights of cells of generation strictly below `n`. -/
@[expose] noncomputable def liveCutMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : Ulam, if u.length < n then birthWeight q (cellAt α x y l u t) else 0

theorem measurable_liveCutMass {α x q : ℝ} (t : ℝ≥0) (n : ℕ) :
    Measurable[enrichedFiltration α x ξ ζ t, inferInstance]
      (fun w => liveCutMass α x q (ξ w) (ζ w) t n) := by
  classical
  let f (z : ℝ × ℕ) := if z.2 < n then birthWeight q z.1 else 0
  have hf : Measurable f := ((measurable_birthWeight q).comp measurable_fst).ite
    (measurableSet_lt measurable_snd measurable_const) measurable_const
  have he (w : Ω) : liveCutMass α x q (ξ w) (ζ w) t n =
      ∫⁻ z, f z ∂enrichedPop α x (ξ w) (ζ w) t := by
    rw [enrichedPop, lintegral_sum_measure]
    apply tsum_congr
    intro u
    by_cases h : 0 < cellAt α x (ξ w) (ζ w) u t
    · rw [ite_eq_left h, lintegral_dirac' _ hf]
    · rw [ite_eq_right h, lintegral_zero_measure]
      simp [birthWeight, h]
  simp_rw [he]
  rw [enrichedFiltration_eq_comap_past]
  have hp : Measurable[MeasurableSpace.comap (enrichedPast α x ξ ζ t) inferInstance, _]
      (enrichedPast α x ξ ζ t) := fun s hs => ⟨s, hs, rfl⟩
  exact (Measure.measurable_lintegral hf).comp ((measurable_pi_apply (⟨t, le_rfl⟩ : Iic t)).comp hp)

/-- The unborn component of the generation mass projects onto the finite living mass given the
whole enriched past. -/
theorem condExp_unborn_eq_liveCutMass (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) (n : ℕ) :
    μ[fun w => (unbornBirthMass α x q (ξ w) (ζ w) t n).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => (liveCutMass α x q (ξ w) (ζ w) t n).toReal := by
  have := (h.isDriver []).isProbabilityMeasure
  let F (w : Ω) := unbornBirthMass α x q (ξ w) (ζ w) t n
  let G (w : Ω) := liveCutMass α x q (ξ w) (ζ w) t n
  have hm : enrichedFiltration α x ξ ζ t ≤ mΩ := enrichedFiltration_le h α x t
  have hf : Measurable F := by
    apply Measurable.tsum
    intro u
    have hb := (measurable_birthTime_generation (α := α) (x := x) h (n := n) u.val
      (u.property.le.trans (Nat.le_succ n))).mono (genFiltration_le h α x n) le_rfl
    exact ((measurable_birthWeight q).comp (measurable_cell_eval h α x u 0)).ite
      (measurableSet_lt measurable_const hb) measurable_const
  have hg : Measurable[enrichedFiltration α x ξ ζ t, _] G := measurable_liveCutMass t n
  have hF : (∫⁻ w, F w ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [← N19.lintegral_genSum h hq hneg hx α n]
    apply lintegral_mono
    intro w
    apply ENNReal.tsum_le_tsum
    intro u
    change (if (t : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) u then birthWeight q (cell α x (ξ w) (ζ w) u 0) else 0)
      ≤ birthWeight q (cell α x (ξ w) (ζ w) u 0)
    split_ifs <;> simp
  have hG : (∫⁻ w, G w ∂μ) ≠ ⊤ := by
    have he := setLIntegral_unborn_eq_live h (α := α) hq hneg hx t n (s := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at he
    exact he ▸ hF
  have hg' := hg.mono hm le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_toReal_of_lintegral_ne_top hf.aemeasurable hF)
    (fun s _ _ => (integrable_toReal_of_lintegral_ne_top hg'.aemeasurable hG).integrableOn) ?_
    hg.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  rw [integral_toReal hg'.aemeasurable (ae_restrict_of_ae (ae_lt_top hg' hG)),
    integral_toReal hf.aemeasurable (ae_restrict_of_ae (ae_lt_top hf hF))]
  exact congrArg ENNReal.toReal (setLIntegral_unborn_eq_live h hq hneg hx t n hs).symm

/-- The generation-`n` birth weight already born at the cut. -/
@[expose] noncomputable def bornBirthMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n}, if birthTime α x y l u ≤ t then
    birthWeight q (cell α x y l u 0) else 0

theorem unborn_add_born_eq_genSum (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (n : ℕ) :
    unbornBirthMass α x q y l t n + bornBirthMass α x q y l t n = genSum α x y l q n := by
  rw [unbornBirthMass, bornBirthMass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro u
  change (if (t : ℝ≥0∞) < birthTime α x y l u then _ else 0) +
    (if birthTime α x y l u ≤ t then _ else 0) = birthWeight q (cell α x y l u 0)
  by_cases h : (t : ℝ≥0∞) < birthTime α x y l u
  · simp [h, h.not_ge]
  · simp [h, le_of_not_gt h]

private theorem measurable_birthMassPair (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (fun w => unbornBirthMass α x q (ξ w) (ζ w) t n) ∧
      Measurable (fun w => bornBirthMass α x q (ξ w) (ζ w) t n) := by
  have Hb (u : Ulam) (hu : u.length = n) : Measurable (fun w => birthTime α x (ξ w) (ζ w) u) :=
    (measurable_birthTime_generation h (n := n) u (hu.le.trans (Nat.le_succ n))).mono
      (genFiltration_le h α x n) le_rfl
  exact ⟨Measurable.tsum fun u => ((measurable_birthWeight q).comp (measurable_cell_eval h α x u 0)).ite
      (measurableSet_lt measurable_const (Hb u u.property)) measurable_const,
    Measurable.tsum fun u => ((measurable_birthWeight q).comp (measurable_cell_eval h α x u 0)).ite
      (measurableSet_le (Hb u u.property) measurable_const) measurable_const⟩

theorem measurable_bornBirthMass (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (fun w => bornBirthMass α x q (ξ w) (ζ w) t n) :=
  (measurable_birthMassPair h α x q t n).2

/-- The finite cut decomposes the conditional generation mass into the living mass and the
conditional mass already born. -/
theorem condExp_genSum_eq_liveCutMass_add (h : IsCellDriving c ξ ζ μ) {α q x : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) (n : ℕ) :
    μ[fun w => (genSum α x (ξ w) (ζ w) q n).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => (liveCutMass α x q (ξ w) (ζ w) t n).toReal +
        μ[fun w => (bornBirthMass α x q (ξ w) (ζ w) t n).toReal | enrichedFiltration α x ξ ζ t] w := by
  have := (h.isDriver []).isProbabilityMeasure
  let F (w : Ω) := unbornBirthMass α x q (ξ w) (ζ w) t n
  let G (w : Ω) := bornBirthMass α x q (ξ w) (ζ w) t n
  let B (w : Ω) := genSum α x (ξ w) (ζ w) q n
  have he (w : Ω) : F w + G w = B w := unborn_add_born_eq_genSum α x q (ξ w) (ζ w) t n
  have hB : (∫⁻ w, B w ∂μ) ≠ ⊤ :=
    by rw [N19.lintegral_genSum h hq hneg hx α n]; exact ENNReal.ofReal_ne_top
  have hF : (∫⁻ w, F w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (lintegral_mono fun w => (he w) ▸ le_self_add)
  have hG : (∫⁻ w, G w ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (lintegral_mono fun w => (he w) ▸ le_add_self)
  have hf : AEMeasurable F μ := (measurable_birthMassPair h α x q t n).1.aemeasurable
  have hg : AEMeasurable G μ := (measurable_birthMassPair h α x q t n).2.aemeasurable
  have he' : (fun w => (B w).toReal) =ᵐ[μ] (fun w => (F w).toReal) + fun w => (G w).toReal := by
    filter_upwards [ae_lt_top' hf hF, ae_lt_top' hg hG] with w hw hw'
    change (B w).toReal = (F w).toReal + (G w).toReal
    rw [← he w, ENNReal.toReal_add hw.ne hw'.ne]
  exact (condExp_congr_ae he').trans ((condExp_add (integrable_toReal_of_lintegral_ne_top hf hF)
    (integrable_toReal_of_lintegral_ne_top hg hG) _).trans
    ((condExp_unborn_eq_liveCutMass h hq hneg hx t n).add EventuallyEq.rfl))

/-- The expected living mass through any finite depth is bounded by the initial power. -/
theorem lintegral_liveCutMass_le (h : IsCellDriving c ξ ζ μ) {α q x : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) (n : ℕ) :
    (∫⁻ w, liveCutMass α x q (ξ w) (ζ w) t n ∂μ) ≤ ENNReal.ofReal (x ^ q) := by
  have he := setLIntegral_unborn_eq_live h (α := α) hq hneg hx t n (s := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  unfold liveCutMass
  rw [← he, ← N19.lintegral_genSum h hq hneg hx α n]
  apply lintegral_mono
  intro w
  apply ENNReal.tsum_le_tsum
  intro u
  change (if (t : ℝ≥0∞) < birthTime α x (ξ w) (ζ w) u then birthWeight q (cell α x (ξ w) (ζ w) u 0) else 0)
    ≤ birthWeight q (cell α x (ξ w) (ζ w) u 0)
  split_ifs <;> simp

theorem tendsto_liveCutMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    Tendsto (liveCutMass α x q y l t) atTop (𝓝 (popSum α x y l q t)) :=
  tendsto_tsum_live_cut (fun v => birthWeight q (cellAt α x y l v t))

theorem liveCutMass_le_popSum (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) (n : ℕ) :
    liveCutMass α x q y l t n ≤ popSum α x y l q t := by
  apply ENNReal.tsum_le_tsum
  intro u
  change (if u.length < n then birthWeight q (cellAt α x y l u t) else 0) ≤ birthWeight q (cellAt α x y l u t)
  split_ifs <;> simp

theorem measurable_popSum (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) :
    Measurable (fun w => popSum α x (ξ w) (ζ w) q t) :=
  Measurable.tsum fun u => (measurable_birthWeight q).comp (measurable_cellAt h α x u t)

/-- The expected full population weight is bounded by the initial power at each root. -/
theorem lintegral_popSum_le (h : IsCellDriving c ξ ζ μ) {α q x : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ) ≤ ENNReal.ofReal (x ^ q) := by
  let f (n : ℕ) (w : Ω) := liveCutMass α x q (ξ w) (ζ w) t n
  have hf (n : ℕ) : Measurable (f n) := (measurable_liveCutMass t n).mono
    (enrichedFiltration_le h α x t) le_rfl
  have he (w : Ω) : popSum α x (ξ w) (ζ w) q t = liminf (fun n => f n w) atTop :=
    (tendsto_liveCutMass α x q (ξ w) (ζ w) t).liminf_eq.symm
  simp_rw [he]
  refine (lintegral_liminf_le' (fun n => (hf n).aemeasurable)).trans ?_
  rw [liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun n => (iInf_le_of_le n (iInf_le _ le_rfl)).trans
    (lintegral_liveCutMass_le h (α := α) hq hneg hx t n)

end GrowthFragmentationMartingales.N26
