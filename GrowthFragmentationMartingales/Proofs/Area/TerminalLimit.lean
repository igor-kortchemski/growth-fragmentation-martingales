/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.TimeLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Identification of the projected terminal mass in Theorem 3.7 (`T3`)

For nonnegative index, the population weight at integer times is the projection of the
lower-root genealogical terminal mass `Z` on the enriched past. Its limit `Y` is the projection
of `Z` on the whole enriched history. This file proves `Y = Z` almost surely, so that the
population weight converges to `Z` along every nondecreasing cofinal sequence of times.

1. A subtree rooted at depth `k` and born by `t` has, on every event of the driver rows of depth
   below `k`, the mean population weight of its root birth weight (independence of the subtree
   drivers and the exact population mean at nonnegative index).
2. Hence on such events the depth-`k` weight born by `t` has integral at most the population
   weight. Letting `t → ∞` and comparing total means gives that the projection of `Y` on those
   rows is the depth-`k` weight.
3. Lévy's upward theorem along the rows identifies the projection of `Y` on all rows with `Z`.
   Testing against the bounded strictly increasing function `arctan` then gives `Y = Z`.
4. For a countable set of times, the oscillation after an integer time `k` is dominated by the
   nonnegative martingale `s ↦ 𝔼[|Z - M(k)| | ℱ̄_s]`. Its maximal inequality and the `L¹`
   convergence of `M(k)` to `Z` give almost sure convergence simultaneously along the set.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20

/-! ### Elementary facts -/

theorem tsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞} (hf : Monotone f) :
    ∑' i, ⨆ n, f n i = ⨆ n, ∑' i, f n i := by
  refine le_antisymm ?_ (iSup_le fun n => ENNReal.tsum_le_tsum fun i => le_iSup (fun n => f n i) n)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [ENNReal.finsetSum_iSup (f := fun i n => f n i)
    (fun a b => ⟨max a b, fun i => ⟨hf (le_max_left a b) i, hf (le_max_right a b) i⟩⟩)]
  exact iSup_mono fun n => ENNReal.sum_le_tsum F

theorem eq_of_le_of_le_of_add_eq {a b a' b' : ℝ≥0∞} (h₁ : a ≤ b) (h₂ : a' ≤ b')
    (he : b + b' = a + a') (hfin : a + a' ≠ ⊤) : a = b := by
  have hb : b ≠ ⊤ := fun hb => hfin (he.symm.trans (by simp [hb]))
  have hb' : b' ≠ ⊤ := fun hb => hfin (he.symm.trans (by simp [hb]))
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb h₁
  have ha' : a' ≠ ⊤ := ne_top_of_le_ne_top hb' h₂
  have h₁' := (ENNReal.toReal_le_toReal ha hb).mpr h₁
  have h₂' := (ENNReal.toReal_le_toReal ha' hb').mpr h₂
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hb hb', ENNReal.toReal_add ha ha'] at he'
  exact (ENNReal.toReal_eq_toReal_iff' ha hb).mp (by linarith)

private theorem negJumpSize_zero_path (j : ℕ) : negJumpSize (fun _ => (0 : ℝ)) j = 0 :=
  negJumpSize_eq_zero_of_unranked fun ⟨s, hs⟩ => by
    have h := hs.1
    simp [negJump] at h

/-- A cell that is never born is at the cemetery at every age. -/
theorem cell_eq_zero_of_birthTime_eq_top (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) :
    ∀ u : Ulam, birthTime α x y l u = ⊤ → cell α x y l u = fun _ => 0
  | [], h => by simp [birthTime] at h
  | j :: u, h => by
    have h' : birthTime α x y l u + negJumpTime (cell α x y l u) j = ⊤ := h
    have hz : negJumpSize (cell α x y l u) j = 0 := by
      rcases ENNReal.add_eq_top.mp h' with h₁ | h₁
      · rw [cell_eq_zero_of_birthTime_eq_top α x y l u h₁]
        exact negJumpSize_zero_path j
      · exact negJumpSize_eq_zero_of_unranked fun hs => negJumpTime_ne_top_iff.mpr hs h₁
    funext s
    change cellProcess α (negJumpSize (cell α x y l u) j) (y (j :: u)) (l (j :: u)) s = 0
    simp [cellProcess, hz]

theorem initialSize_eq_zero_of_birthTime_eq_top {α x : ℝ} {y : Ulam → Path}
    {l : Ulam → ℝ≥0∞} {u : Ulam} (h : birthTime α x y l u = ⊤) : initialSize α x y l u = 0 := by
  cases u with
  | nil => simp [birthTime] at h
  | cons j u =>
    have h' : birthTime α x y l u + negJumpTime (cell α x y l u) j = ⊤ := h
    change negJumpSize (cell α x y l u) j = 0
    rcases ENNReal.add_eq_top.mp h' with h₁ | h₁
    · rw [cell_eq_zero_of_birthTime_eq_top α x y l u h₁]
      exact negJumpSize_zero_path j
    · exact negJumpSize_eq_zero_of_unranked fun hs => negJumpTime_ne_top_iff.mpr hs h₁

theorem cell_eq_zero_of_nonpos {α x : ℝ} (hx : x ≤ 0) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) :
    ∀ u : Ulam, cell α x y l u = fun _ => 0
  | [] => by
    funext s
    change cellProcess α x (y []) (l []) s = 0
    simp [cellProcess, not_lt.mpr hx]
  | j :: u => by
    funext s
    change cellProcess α (negJumpSize (cell α x y l u) j) (y (j :: u)) (l (j :: u)) s = 0
    rw [cell_eq_zero_of_nonpos hx y l u, negJumpSize_zero_path]
    simp [cellProcess]

theorem popSum_eq_zero_of_nonpos {α x : ℝ} (hx : x ≤ 0) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (q : ℝ) (t : ℝ≥0) : popSum α x y l q t = 0 := by
  unfold popSum
  refine ENNReal.tsum_eq_zero.mpr fun u => ?_
  have : cellAt α x y l u t = 0 := by
    unfold cellAt
    split_ifs <;> simp [cell_eq_zero_of_nonpos hx y l u]
  simp [this]

/-! ### Subtree populations -/

/-- The population weight at time `t` of the subtree rooted at `u`. -/
@[expose] noncomputable def subtreePopSum (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (u : Ulam) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' v : Ulam, N20.birthWeight q (cellAt α x y l (v ++ u) t)

theorem tsum_subtreePopSum_le_popSum (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (k : ℕ) :
    ∑' u : {u : Ulam // u.length = k}, subtreePopSum α x q y l u t ≤ popSum α x y l q t := by
  have hinj : Function.Injective (fun p : {u : Ulam // u.length = k} × Ulam => p.2 ++ p.1.val) := by
    rintro ⟨⟨u, hu⟩, v⟩ ⟨⟨u', hu'⟩, v'⟩ he
    change v ++ u = v' ++ u' at he
    obtain ⟨h₁, h₂⟩ := List.append_inj' he (hu.trans hu'.symm)
    subst h₁
    subst h₂
    rfl
  unfold subtreePopSum
  rw [← ENNReal.tsum_prod]
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w => N20.birthWeight q (cellAt α x y l w t))

theorem subtreePopSum_eq_popSum {α x q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞} {u : Ulam}
    {t : ℝ≥0} (hb : birthTime α x y l u ≤ t) :
    subtreePopSum α x q y l u t = popSum α (initialSize α x y l u) (fun w => y (w ++ u))
      (fun w => l (w ++ u)) q (t - (birthTime α x y l u).toNNReal) := by
  have hne : birthTime α x y l u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  have ht : (birthTime α x y l u).toNNReal + (t - (birthTime α x y l u).toNNReal) = t := by
    have : (birthTime α x y l u).toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
      exact hb
    exact add_tsub_cancel_of_le this
  unfold subtreePopSum popSum
  refine tsum_congr fun v => ?_
  rw [← cellAt_subtree α x y l u v hne, ht]
  rfl

/-- Test function on a parameter and a driving array: a weight times the population of the
cell system started from the parameter size, at the parameter time. -/
@[expose] noncomputable def subtreeTest (α q : ℝ) (p : (ℝ≥0∞ × ℝ × ℝ≥0) × DrivingArray) : ℝ≥0∞ :=
  p.1.1 * popSum α p.1.2.1 (fun v => (p.2 v).1.1) (fun v => (p.2 v).2) q p.1.2.2

theorem measurable_subtreeTest (α q : ℝ) : Measurable (subtreeTest α q) := by
  refine measurable_fst.fst.mul (Measurable.tsum fun v => ?_)
  exact (N20.measurable_birthWeight q).comp
    (measurable_cellAt_param (x := fun p : (ℝ≥0∞ × ℝ × ℝ≥0) × DrivingArray => p.1.2.1)
      (y := fun p v => (p.2 v).1) (l := fun p v => (p.2 v).2)
      measurable_fst.snd.fst (fun v => ((measurable_pi_apply v).comp measurable_snd).fst)
      (fun v => ((measurable_pi_apply v).comp measurable_snd).snd) α v measurable_fst.snd.snd)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Integration of a function of two independent variables by iterated integration. -/
theorem lintegral_comp_indepFun {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [IsProbabilityMeasure μ] {P : Ω → E} {V : Ω → F} (hP : Measurable P)
    (hV : Measurable V) (hI : IndepFun P V μ) {Φ : E × F → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ (P w, V w) ∂μ = ∫⁻ w, ∫⁻ w', Φ (P w, V w') ∂μ ∂μ := by
  refine (lintegral_map hΦ (hP.prodMk hV)).symm.trans ?_
  rw [(indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hV.aemeasurable).mp hI,
    lintegral_prod _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_right' hP]
  refine lintegral_congr fun w => ?_
  exact lintegral_map (hΦ.comp measurable_prodMk_left) hV

private theorem measurable_birthTime_prev (h : IsCellDriving c ξ ζ μ) (α x : ℝ)
    {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable[previousFiltration h n, inferInstance] (fun w => birthTime α x (ξ w) (ζ w) u) := by
  cases n with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    subst u
    exact measurable_const
  | succ n =>
    exact (measurable_birthTime_generation h u hu).mono
      (genFiltration_le_previousFiltration h α x (Nat.lt_succ_self n)) le_rfl

/-- The subtree rooted at a depth-`k` cell born by `t` has, on every event of the preceding
driver rows, the expected population weight of its root birth weight. -/
theorem setLIntegral_subtreePopSum_eq (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hα : 0 ≤ α) (t : ℝ≥0)
    {k : ℕ} (u : Ulam) (hu : u.length = k) {s : Set Ω}
    (hs : MeasurableSet[previousFiltration h k] s) :
    (∫⁻ w in s, (if birthTime α x (ξ w) (ζ w) u ≤ t then
        subtreePopSum α x m (ξ w) (ζ w) u t else 0) ∂μ) =
      ∫⁻ w in s, (if birthTime α x (ξ w) (ζ w) u ≤ t then
        N20.birthWeight m (initialSize α x (ξ w) (ζ w) u) else 0) ∂μ := by
  have := (h.isDriver []).isProbabilityMeasure
  let b (w : Ω) := birthTime α x (ξ w) (ζ w) u
  let z (w : Ω) := initialSize α x (ξ w) (ζ w) u
  let E := s ∩ {w | b w ≤ t}
  have hb : Measurable[previousFiltration h k, _] b := measurable_birthTime_prev h α x u hu.le
  have hz : Measurable[previousFiltration h k, _] z :=
    measurable_initialSize_previousFiltration h α x u hu.le
  have hE : MeasurableSet[previousFiltration h k] E := hs.inter (measurableSet_le hb measurable_const)
  let P (w : Ω) : ℝ≥0∞ × ℝ × ℝ≥0 := (E.indicator 1 w, z w, t - (b w).toNNReal)
  have hP : Measurable[previousFiltration h k, _] P :=
    (measurable_const.indicator hE).prodMk (hz.prodMk (measurable_const.sub hb.ennreal_toNNReal))
  let V (w : Ω) : DrivingArray := fun v => drivingArray h w (v ++ u)
  have hV : Measurable V := Measurable.of_eval fun v => (measurable_drivingArray h).eval (a := v ++ u)
  have hI : IndepFun P V μ := by
    obtain ⟨G, hG, hGP⟩ := hP.exists_eq_measurable_comp
    let S : Set Ulam := {v | v.length < k}
    let T : Set Ulam := {v | k ≤ v.length}
    have hd : Disjoint S T := Set.disjoint_left.mpr fun v hv hv' =>
      (show v.length < k from hv).not_ge (show k ≤ v.length from hv')
    have hI := (iIndepFun_drivingArray h).indepFun_set S T hd
      (fun v => (measurable_drivingArray h).eval (a := v))
    let J (d : T → KilledDriver) : DrivingArray := fun v => d ⟨v ++ u, by
      change k ≤ (v ++ u).length
      simp only [List.length_append]
      omega⟩
    have hJ : Measurable J := Measurable.of_eval fun v => measurable_pi_apply _
    rw [hGP]
    exact hI.comp hG hJ
  have hS : MeasurableSet s := (previousFiltration h).le k _ hs
  have hPm : Measurable P := hP.mono ((previousFiltration h).le k) le_rfl
  have hmain := lintegral_comp_indepFun (μ := μ) hPm hV hI (measurable_subtreeTest α m)
  have hl : (∫⁻ w in s, (if b w ≤ t then subtreePopSum α x m (ξ w) (ζ w) u t else 0) ∂μ) =
      ∫⁻ w, subtreeTest α m (P w, V w) ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun w => ?_
    change s.indicator (fun w => if b w ≤ t then subtreePopSum α x m (ξ w) (ζ w) u t else 0) w =
      E.indicator 1 w * popSum α (z w) (fun v => ξ w (v ++ u)) (fun v => ζ w (v ++ u)) m
        (t - (b w).toNNReal)
    by_cases hw : w ∈ s
    · by_cases hbt : b w ≤ t
      · rw [indicator_of_mem hw, ite_eq_left hbt, indicator_of_mem (show w ∈ E from ⟨hw, hbt⟩),
          Pi.one_apply, one_mul]
        exact subtreePopSum_eq_popSum hbt
      · rw [indicator_of_mem hw, ite_eq_right hbt, indicator_of_notMem (fun hE => hbt hE.2),
          zero_mul]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun hE => hw hE.1), zero_mul]
  have hr (w : Ω) : (∫⁻ w', subtreeTest α m (P w, V w') ∂μ) =
      E.indicator 1 w * N20.birthWeight m (z w) := by
    change (∫⁻ w', E.indicator 1 w * popSum α (z w) (fun v => ξ w' (v ++ u))
      (fun v => ζ w' (v ++ u)) m (t - (b w).toNNReal) ∂μ) = _
    rw [lintegral_const_mul _ (measurable_popSum (isCellDriving_subtree h u) α (z w) m _)]
    congr 1
    rcases le_or_gt (z w) 0 with hz0 | hz0
    · simp [popSum_eq_zero_of_nonpos hz0, N20.birthWeight, not_lt.mpr hz0]
    · rw [lintegral_popSum_lower_eq (isCellDriving_subtree h u) ha hm hz0 hα]
      simp [N20.birthWeight, hz0]
  change (∫⁻ w in s, (if b w ≤ t then subtreePopSum α x m (ξ w) (ζ w) u t else 0) ∂μ) =
    ∫⁻ w in s, (if b w ≤ t then N20.birthWeight m (z w) else 0) ∂μ
  rw [hl, hmain]
  simp_rw [hr]
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ s
  · by_cases hbt : b w ≤ t
    · rw [indicator_of_mem hw, ite_eq_left hbt, indicator_of_mem (show w ∈ E from ⟨hw, hbt⟩),
        Pi.one_apply, one_mul]
    · rw [indicator_of_mem hw, ite_eq_right hbt, indicator_of_notMem (fun hE => hbt hE.2),
        zero_mul]
  · rw [indicator_of_notMem hw, indicator_of_notMem (fun hE => hw hE.1), zero_mul]

/-- The depth-`k` initial weight. -/
@[expose] noncomputable def initialMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (k : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = k}, N20.birthWeight q (initialSize α x y l u)

/-- The depth-`k` initial weight already born at time `t`. -/
@[expose] noncomputable def bornInitialMass (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (t : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = k}, if birthTime α x y l u ≤ t then
    N20.birthWeight q (initialSize α x y l u) else 0

theorem initialMass_eq_iSup (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (k : ℕ) :
    initialMass α x q y l k = ⨆ n : ℕ, bornInitialMass α x q y l n k := by
  classical
  have hmono : Monotone fun (n : ℕ) (u : {u : Ulam // u.length = k}) =>
      if birthTime α x y l u ≤ ((n : ℝ≥0) : ℝ≥0∞) then
        N20.birthWeight q (initialSize α x y l u) else 0 := by
    intro n n' hnn' u
    by_cases hb : birthTime α x y l u ≤ ((n : ℝ≥0) : ℝ≥0∞)
    · have hb' : birthTime α x y l u ≤ ((n' : ℝ≥0) : ℝ≥0∞) :=
        hb.trans (by exact_mod_cast hnn')
      simp only [hb, hb', ite_true, le_refl]
    · simp only [hb, ite_false, zero_le]
  unfold initialMass bornInitialMass
  rw [← tsum_iSup_of_monotone hmono]
  refine tsum_congr fun u => le_antisymm ?_ (iSup_le fun n => by split_ifs <;> simp)
  by_cases hb : birthTime α x y l u = ⊤
  · simp [initialSize_eq_zero_of_birthTime_eq_top hb, N20.birthWeight]
  · obtain ⟨n, hn⟩ := exists_nat_ge (birthTime α x y l u).toNNReal
    refine le_iSup_of_le n ?_
    have hbn : birthTime α x y l u ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hb]
      exact_mod_cast hn
    simp only [hbn, ite_true, le_refl]

/-- On events of the preceding driver rows, the depth-`k` weight born by `t` is bounded by the
population weight at `t`. -/
theorem setLIntegral_bornInitialMass_le_popSum (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hα : 0 ≤ α) (t : ℝ≥0)
    (k : ℕ) {s : Set Ω} (hs : MeasurableSet[previousFiltration h k] s) :
    (∫⁻ w in s, bornInitialMass α x m (ξ w) (ζ w) t k ∂μ) ≤
      ∫⁻ w in s, popSum α x (ξ w) (ζ w) m t ∂μ := by
  classical
  have hb (u : Ulam) : Measurable (fun w => birthTime α x (ξ w) (ζ w) u) :=
    (measurable_birthTime_prev h α x u le_rfl).mono ((previousFiltration h).le _) le_rfl
  have hsub (u : Ulam) : Measurable (fun w => subtreePopSum α x m (ξ w) (ζ w) u t) :=
    Measurable.tsum fun v => (N20.measurable_birthWeight m).comp (measurable_cellAt h α x (v ++ u) t)
  calc
    _ = ∑' u : {u : Ulam // u.length = k}, ∫⁻ w in s, (if birthTime α x (ξ w) (ζ w) u ≤ t then
          N20.birthWeight m (initialSize α x (ξ w) (ζ w) u) else 0) ∂μ :=
        lintegral_tsum fun u => (((N20.measurable_birthWeight m).comp
          (measurable_initialSize h α x u)).ite (measurableSet_le (hb u) measurable_const)
            measurable_const).aemeasurable
    _ = ∑' u : {u : Ulam // u.length = k}, ∫⁻ w in s, (if birthTime α x (ξ w) (ζ w) u ≤ t then
          subtreePopSum α x m (ξ w) (ζ w) u t else 0) ∂μ :=
        tsum_congr fun u => (setLIntegral_subtreePopSum_eq h ha hm hα t u u.property hs).symm
    _ = ∫⁻ w in s, ∑' u : {u : Ulam // u.length = k}, (if birthTime α x (ξ w) (ζ w) u ≤ t then
          subtreePopSum α x m (ξ w) (ζ w) u t else 0) ∂μ :=
        (lintegral_tsum (μ := μ.restrict s) fun u : {u : Ulam // u.length = k} =>
          ((hsub u.val).ite (measurableSet_le (hb u.val) measurable_const)
            measurable_const).aemeasurable).symm
    _ ≤ _ := lintegral_mono fun w => (ENNReal.tsum_le_tsum fun u => by split_ifs <;> simp).trans
        (tsum_subtreePopSum_le_popSum α x m (ξ w) (ζ w) t k)

theorem bornInitialMass_mono (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) {t t' : ℝ≥0}
    (htt' : t ≤ t') (k : ℕ) : bornInitialMass α x q y l t k ≤ bornInitialMass α x q y l t' k := by
  classical
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases hb : birthTime α x y l u ≤ t
  · have hb' : birthTime α x y l u ≤ t' := hb.trans (ENNReal.coe_le_coe.mpr htt')
    simp only [hb, hb', ite_true, le_refl]
  · simp only [hb, ite_false, zero_le]

theorem measurable_bornInitialMass (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) (k : ℕ) :
    Measurable fun w => bornInitialMass α x q (ξ w) (ζ w) t k := by
  classical
  exact Measurable.tsum fun u => ((N20.measurable_birthWeight q).comp
    (measurable_initialSize h α x u)).ite (measurableSet_le
      ((measurable_birthTime_prev h α x u.val le_rfl).mono ((previousFiltration h).le _) le_rfl)
      measurable_const) measurable_const

theorem abs_arctan_le_two (y : ℝ) : ‖Real.arctan y‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y,
    Real.pi_le_four]

/-- A bounded test of a function measurable for a sub-sigma-field can be moved across the
conditional expectation. -/
theorem integral_arctan_mul_condExp {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : StronglyMeasurable[m'] f) (hg : Integrable g μ) :
    ∫ w, Real.arctan (f w) * g w ∂μ = ∫ w, Real.arctan (f w) * μ[g | m'] w ∂μ := by
  refine (integral_condExp hm').symm.trans ?_
  exact integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hm'
    (Real.continuous_arctan.comp_stronglyMeasurable hf) hg 2
    (ae_of_all _ fun w => abs_arctan_le_two _))

/-- For nonnegative index, the genealogical terminal mass coincides almost surely with its
projection on the whole enriched history. -/
theorem condExp_genLimit_iSup_eq (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    μ[fun v => (genLimit α x (ξ v) (ζ v) m).toReal | ⨆ s, enrichedFiltration α x ξ ζ s] =ᵐ[μ]
      fun v => (genLimit α x (ξ v) (ζ v) m).toReal := by
  have := (h.isDriver []).isProbabilityMeasure
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let Z (w : Ω) := (genLimit α x (ξ w) (ζ w) m).toReal
  have h𝓕 : (⨆ s, enrichedFiltration α x ξ ζ s) ≤ mΩ :=
    iSup_le fun s => enrichedFiltration_le h α x s
  let F : Filtration ℕ mΩ := ⟨fun n => enrichedFiltration α x ξ ζ (n : ℝ≥0),
    fun i j hij => monotone_enrichedFiltration α x (Nat.mono_cast hij),
    fun n => enrichedFiltration_le h α x n⟩
  have hFs : (⨆ n, F n) = ⨆ s, enrichedFiltration α x ξ ζ s := by
    refine le_antisymm (iSup_le fun n => le_iSup (enrichedFiltration α x ξ ζ) (n : ℝ≥0)) ?_
    refine iSup_le fun s => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact (monotone_enrichedFiltration α x hn).trans (le_iSup (fun n => F n) n)
  let Y := μ[Z | ⨆ s, enrichedFiltration α x ξ ζ s]
  have hZm : Measurable fun w => genLimit α x (ξ w) (ζ w) m := measurable_genLimit h α x m
  have hfinZ : (∫⁻ w, genLimit α x (ξ w) (ζ w) m ∂μ) = ENNReal.ofReal (x ^ m) :=
    lintegral_genLimit_lower h ha hm hx
  have hfinZ' : (∫⁻ w, genLimit α x (ξ w) (ζ w) m ∂μ) ≠ ⊤ := by
    rw [hfinZ]; exact ENNReal.ofReal_ne_top
  have hiZ : Integrable Z μ := integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hfinZ'
  have hZ0 : 0 ≤ᵐ[μ] Z := ae_of_all _ fun w => ENNReal.toReal_nonneg
  have hY0 : 0 ≤ᵐ[μ] Y := condExp_nonneg hZ0
  have hiY : Integrable Y μ := integrable_condExp
  have hintZ : ∫ w, Z w ∂μ = x ^ m := by
    rw [integral_toReal hZm.aemeasurable (ae_lt_top hZm hfinZ'), hfinZ,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le m)]
  have hintY : ∫ w, Y w ∂μ = x ^ m := (integral_condExp h𝓕).trans hintZ
  -- The population mass at integer times is the projection on the enriched past.
  have he (n : ℕ) : μ[Z | F n] =ᵐ[μ] fun w => (popSum α x (ξ w) (ζ w) m n).toReal := by
    filter_upwards [condExp_genLimit_eq_area_add_popSum_of_nonneg h ha hm hx hα hA (n : ℝ≥0),
      ae_areaMeasure_finiteTime_eq_zero h ha hm hx hα hA] with w hw hz
    have hz' : A w {l | leafBirthTime α x (ξ w) (ζ w) l ≤ ((n : ℝ≥0) : ℝ≥0∞)} = 0 :=
      le_antisymm ((measure_mono fun l (hl : leafBirthTime α x (ξ w) (ζ w) l ≤
        ((n : ℝ≥0) : ℝ≥0∞)) => hl.trans_lt ENNReal.coe_lt_top).trans_eq hz) bot_le
    change μ[fun v => (genLimit α x (ξ v) (ζ v) m).toReal |
      enrichedFiltration α x ξ ζ (n : ℝ≥0)] w = _
    simpa only [hz', ENNReal.toReal_zero, zero_add] using hw
  have hPm (n : ℕ) : Measurable fun w => popSum α x (ξ w) (ζ w) m n := measurable_popSum h α x m n
  have hPfin (n : ℕ) : (∫⁻ w, popSum α x (ξ w) (ζ w) m n ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hq ha.1 hx n)
  -- Lévy's upward theorem in `L¹` for the enriched history.
  have hL1 : Tendsto (fun n => eLpNorm (μ[Z | F n] - Y) 1 μ) atTop (𝓝 0) := by
    have h₀ := tendsto_eLpNorm_condExp (ℱ := F) (μ := μ) Z
    rwa [hFs] at h₀
  have hset (s : Set Ω) : Tendsto (fun n : ℕ => ∫ w in s, μ[Z | F n] w ∂μ) atTop
      (𝓝 (∫ w in s, Y w ∂μ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ => zero_le)
      fun n => ?_
    rw [edist_eq_enorm_sub, ← integral_sub integrable_condExp.integrableOn hiY.integrableOn,
      eLpNorm_one_eq_lintegral_enorm (integrable_condExp.sub hiY).aestronglyMeasurable]
    exact (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_le_lintegral _ _)
  -- Comparison with the depth-`k` weights on events of the preceding driver rows.
  have hstep {k : ℕ} {s : Set Ω} (hs : MeasurableSet[previousFiltration h k] s) (n : ℕ) :
      (∫⁻ w in s, bornInitialMass α x m (ξ w) (ζ w) n k ∂μ) ≤
        ENNReal.ofReal (∫ w in s, μ[Z | F n] w ∂μ) := by
    refine (setLIntegral_bornInitialMass_le_popSum h ha hm hα n k hs).trans_eq ?_
    rw [integral_congr_ae (ae_restrict_of_ae (he n)),
      integral_toReal (hPm n).aemeasurable (ae_restrict_of_ae (ae_lt_top (hPm n) (hPfin n))),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hPfin n) (setLIntegral_le_lintegral _ _))]
  have hgen {k : ℕ} {s : Set Ω} (hs : MeasurableSet[previousFiltration h k] s) :
      (∫⁻ w in s, initialMass α x m (ξ w) (ζ w) k ∂μ) ≤ ENNReal.ofReal (∫ w in s, Y w ∂μ) := by
    simp_rw [initialMass_eq_iSup]
    rw [lintegral_iSup (fun n => measurable_bornInitialMass h α x m n k)
      (fun n n' hnn' w => bornInitialMass_mono α x m (ξ w) (ζ w) (Nat.cast_le.mpr hnn') k)]
    refine iSup_le fun n => ?_
    refine ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hset s)) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    exact (lintegral_mono fun w => bornInitialMass_mono α x m (ξ w) (ζ w)
      (Nat.cast_le.mpr hN) k).trans (hstep hs N)
  have hIm (k : ℕ) : Measurable[previousFiltration h k, _]
      fun w => initialMass α x m (ξ w) (ζ w) k :=
    @Measurable.tsum Ω ℝ≥0∞ _ (previousFiltration h k) _ _ _ _ _ _ _ _ _ _ _ _
      fun u => (N20.measurable_birthWeight m).comp
        (measurable_initialSize_previousFiltration h α x u u.property.le)
  have hIm' (k : ℕ) : Measurable fun w => initialMass α x m (ξ w) (ζ w) k :=
    (hIm k).mono ((previousFiltration h).le k) le_rfl
  have hIgen (k : ℕ) : (fun w => initialMass α x m (ξ w) (ζ w) k) =ᵐ[μ]
      fun w => genSum α x (ξ w) (ζ w) m k := by
    filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x m)] with w hw
    exact tsum_congr fun u => (hw u.val).symm
  have hItot (k : ℕ) : (∫⁻ w, initialMass α x m (ξ w) (ζ w) k ∂μ) = ENNReal.ofReal (x ^ m) :=
    (lintegral_congr_ae (hIgen k)).trans (N19.lintegral_genSum h hq ha.1 hx α k)
  have hproj {k : ℕ} {s : Set Ω} (hs : MeasurableSet[previousFiltration h k] s) :
      (∫⁻ w in s, initialMass α x m (ξ w) (ζ w) k ∂μ) = ENNReal.ofReal (∫ w in s, Y w ∂μ) := by
    have hS : MeasurableSet s := (previousFiltration h).le k _ hs
    refine eq_of_le_of_le_of_add_eq (hgen hs) (hgen hs.compl) ?_ ?_
    · rw [lintegral_add_compl _ hS, hItot, ← ENNReal.ofReal_add
        (integral_nonneg_of_ae (ae_restrict_of_ae hY0))
        (integral_nonneg_of_ae (ae_restrict_of_ae hY0)), integral_add_compl hS hiY, hintY]
    · rw [lintegral_add_compl _ hS, hItot]
      exact ENNReal.ofReal_ne_top
  -- The projection of `Y` on the preceding driver rows is the depth-`k` weight.
  have hcond (k : ℕ) : μ[Y | previousFiltration h k] =ᵐ[μ]
      fun w => (initialMass α x m (ξ w) (ζ w) k).toReal := by
    have hfin : (∫⁻ w, initialMass α x m (ξ w) (ζ w) k ∂μ) ≠ ⊤ := by
      rw [hItot]; exact ENNReal.ofReal_ne_top
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((previousFiltration h).le k) hiY
      (fun s _ _ => (integrable_toReal_of_lintegral_ne_top (hIm' k).aemeasurable hfin).integrableOn)
      (fun s hs _ => ?_) (hIm k).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable).symm
    rw [integral_toReal (hIm' k).aemeasurable (ae_restrict_of_ae (ae_lt_top (hIm' k) hfin)),
      hproj hs, ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hY0))]
  -- Lévy's upward theorem along the driver rows.
  have hG : (⨆ n, previousFiltration h n) ≤ mΩ := iSup_le fun n => (previousFiltration h).le n
  let W := μ[Y | ⨆ n, previousFiltration h n]
  have hWZ : W =ᵐ[μ] Z := by
    filter_upwards [tendsto_ae_condExp (ℱ := previousFiltration h) (μ := μ) Y,
      ae_all_iff.mpr hcond, ae_all_iff.mpr hIgen,
      ae_genMartingale_tendsto_genLimit h (α := α) hq ha.1 hx] with w h₁ h₂ h₃ h₄
    have h₅ : Tendsto (fun n => (initialMass α x m (ξ w) (ζ w) (n + 1)).toReal) atTop
        (𝓝 (Z w)) := by
      refine ((ENNReal.tendsto_toReal h₄.1).comp h₄.2).congr fun n => ?_
      change (genSum α x (ξ w) (ζ w) m (n + 1)).toReal =
        (initialMass α x m (ξ w) (ζ w) (n + 1)).toReal
      rw [show initialMass α x m (ξ w) (ζ w) (n + 1) = genSum α x (ξ w) (ζ w) m (n + 1) from
        h₃ (n + 1)]
    exact tendsto_nhds_unique ((h₁.comp (tendsto_add_atTop_nat 1)).congr fun n => h₂ (n + 1)) h₅
  -- A strictly increasing bounded test function identifies `Y` with `Z`.
  let φ := Real.arctan
  have hφ (y : ℝ) : ‖φ y‖ ≤ 2 := abs_arctan_le_two y
  have hint (f g : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ) :
      Integrable (fun w => φ (f w) * g w) μ :=
    hg.bdd_mul (Real.continuous_arctan.comp_aestronglyMeasurable hf) (ae_of_all _ fun w => hφ _)
  have I1 : ∫ w, φ (Y w) * Z w ∂μ = ∫ w, φ (Y w) * Y w ∂μ :=
    integral_arctan_mul_condExp h𝓕 stronglyMeasurable_condExp hiZ
  have I2 : ∫ w, φ (Z w) * Y w ∂μ = ∫ w, φ (Z w) * Z w ∂μ := by
    have e1 : (fun w => φ (W w) * Y w) =ᵐ[μ] fun w => φ (Z w) * Y w :=
      hWZ.mono fun w hw => by
        change φ (W w) * Y w = φ (Z w) * Y w
        rw [hw]
    have e2 : (fun w => φ (W w) * W w) =ᵐ[μ] fun w => φ (Z w) * Z w :=
      hWZ.mono fun w hw => by
        change φ (W w) * W w = φ (Z w) * Z w
        rw [hw]
    rw [← integral_congr_ae e1, ← integral_congr_ae e2]
    exact integral_arctan_mul_condExp hG stronglyMeasurable_condExp hiY
  have i1 := hint Y Y hiY.aestronglyMeasurable hiY
  have i2 := hint Y Z hiY.aestronglyMeasurable hiZ
  have i3 := hint Z Y hiZ.aestronglyMeasurable hiY
  have i4 := hint Z Z hiZ.aestronglyMeasurable hiZ
  have j12 : Integrable (fun w => φ (Y w) * Y w - φ (Y w) * Z w) μ := i1.sub i2
  have j34 : Integrable (fun w => φ (Z w) * Y w - φ (Z w) * Z w) μ := i3.sub i4
  have hpt : (fun w => (Y w - Z w) * (φ (Y w) - φ (Z w))) =
      fun w => (φ (Y w) * Y w - φ (Y w) * Z w) - (φ (Z w) * Y w - φ (Z w) * Z w) := by
    funext w
    ring
  have hD : ∫ w, (Y w - Z w) * (φ (Y w) - φ (Z w)) ∂μ = 0 := by
    rw [hpt, integral_sub j12 j34, integral_sub i1 i2, integral_sub i3 i4, I1, I2]
    ring
  have hD0 : (0 : Ω → ℝ) ≤ fun w => (Y w - Z w) * (φ (Y w) - φ (Z w)) := fun w => by
    rcases le_total (Y w) (Z w) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.arctan_strictMono.monotone hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.arctan_strictMono.monotone hle))
  have hiD : Integrable (fun w => (Y w - Z w) * (φ (Y w) - φ (Z w))) μ := by
    rw [hpt]
    exact j12.sub j34
  filter_upwards [(integral_eq_zero_iff_of_nonneg hD0 hiD).mp hD] with w hw
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (mul_pos_of_neg_of_neg (sub_neg.mpr hlt)
      (sub_neg.mpr (Real.arctan_strictMono hlt))).ne' hw
  · exact (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (Real.arctan_strictMono hlt))).ne' hw

/-- For nonnegative index the population mass converges almost surely to the genealogical
terminal mass along every nondecreasing cofinal sequence of times. -/
theorem ae_popSum_tendsto_cofinal_genLimit (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (hcof : Tendsto t atTop atTop) :
    ∀ᵐ w ∂μ, Tendsto (fun n => popSum α x (ξ w) (ζ w) m (t n)) atTop
      (𝓝 (genLimit α x (ξ w) (ζ w) m)) := by
  filter_upwards [ae_popSum_tendsto_cofinal_projection h ha hm hx hα hA t ht hcof,
    condExp_genLimit_iSup_eq h ha hm hx hα hA,
    ae_genMartingale_tendsto_genLimit h (α := α) ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx] with w h₁ h₂ h₃
  rwa [h₂, ENNReal.ofReal_toReal h₃.1] at h₁

/-! ### Simultaneous convergence along a countable set of times -/

/-- The nonnegative supermartingale maximal inequality on a finite set of ordered observation
times, with the initial set allowed to be measurable at the starting time. -/
theorem mul_measure_finset_le_of_supermartingale {T : Type*} [LinearOrder T]
    (F : Filtration T mΩ) (X : T → Ω → ℝ≥0∞)
    (hm : ∀ t, Measurable[F t, inferInstance] (X t))
    (hstep : ∀ {s t : T} (_hst : s ≤ t) {A : Set Ω}, MeasurableSet[F s] A →
      (∫⁻ w in A, X t w ∂μ) ≤ ∫⁻ w in A, X s w ∂μ)
    (b : ℝ≥0∞) (S : Finset T) {s : T} (hs : ∀ t ∈ S, s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    b * μ (A ∩ ⋃ t ∈ S, {w | b ≤ X t w}) ≤ ∫⁻ w in A, X s w ∂μ := by
  classical
  induction S using Finset.induction_on_min generalizing s A with
  | empty => simp
  | insert t S ht ih =>
    let B : Set Ω := {w | b ≤ X t w}
    have hB : MeasurableSet[F t] B := measurableSet_le measurable_const (hm t)
    have hst : s ≤ t := hs t (Finset.mem_insert_self _ _)
    have hAt : MeasurableSet[F t] A := F.mono hst A hA
    have hb : b * μ (A ∩ B) ≤ ∫⁻ w in A ∩ B, X t w ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (F.le t _ (hAt.inter hB)) fun w hw => hw.2
    have he : A ∩ (⋃ u ∈ insert t S, {w | b ≤ X u w}) =
        (A ∩ B) ∪ ((A \ B) ∩ ⋃ u ∈ S, {w | b ≤ X u w}) := by
      rw [Finset.set_biUnion_insert]
      ext w
      simp only [B, mem_inter_iff, mem_union, Set.mem_sdiff]
      tauto
    rw [he]
    calc
      _ ≤ b * (μ (A ∩ B) + μ ((A \ B) ∩ ⋃ u ∈ S, {w | b ≤ X u w})) :=
        by gcongr; exact measure_union_le _ _
      _ ≤ (∫⁻ w in A ∩ B, X t w ∂μ) + ∫⁻ w in A \ B, X t w ∂μ := by
        rw [mul_add]
        exact add_le_add hb (ih (fun u hu => (ht u hu).le) (hAt.diff hB))
      _ = ∫⁻ w in A, X t w ∂μ := lintegral_inter_add_sdiff _ _ (F.le t _ hB)
      _ ≤ _ := hstep hst hA

/-- The maximal inequality along any sequence of observation times after the initial one. -/
theorem mul_measure_iUnion_le_of_supermartingale {T : Type*} [LinearOrder T]
    (F : Filtration T mΩ) (X : T → Ω → ℝ≥0∞)
    (hm : ∀ t, Measurable[F t, inferInstance] (X t))
    (hstep : ∀ {s t : T} (_hst : s ≤ t) {A : Set Ω}, MeasurableSet[F s] A →
      (∫⁻ w in A, X t w ∂μ) ≤ ∫⁻ w in A, X s w ∂μ)
    (b : ℝ≥0∞) (s : T) (r : ℕ → T) (hr : ∀ i, s ≤ r i) :
    b * μ (⋃ i, {w | b ≤ X (r i) w}) ≤ ∫⁻ w, X s w ∂μ := by
  classical
  rw [measure_iUnion_eq_iSup_accumulate, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  let S := (Finset.range (n + 1)).image r
  have hS : ∀ t ∈ S, s ≤ t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hr i
  have he : accumulate (fun i => {w | b ≤ X (r i) w}) n = ⋃ t ∈ S, {w | b ≤ X t w} := by
    ext w
    simp only [accumulate, mem_iUnion, mem_ofPred_eq, S, Finset.mem_image, Finset.mem_range,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨i, hi, hw⟩
      exact ⟨r i, ⟨i, hi, rfl⟩, hw⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hw⟩
      exact ⟨i, hi, hw⟩
  rw [he]
  simpa only [univ_inter, Measure.restrict_univ] using
    mul_measure_finset_le_of_supermartingale F X hm hstep b S hS (A := univ) MeasurableSet.univ

/-- For nonnegative index, the population weight converges almost surely to the genealogical
terminal mass simultaneously along all the times of any prescribed sequence. -/
theorem ae_popSum_tendsto_countable (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    (r : ℕ → ℝ≥0) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : ℝ≥0, ∀ i, T ≤ r i →
      edist (popSum α x (ξ w) (ζ w) m (r i)).toReal (genLimit α x (ξ w) (ζ w) m).toReal < ε := by
  have := (h.isDriver []).isProbabilityMeasure
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  let Z (w : Ω) := (genLimit α x (ξ w) (ζ w) m).toReal
  let P (s : ℝ≥0) (w : Ω) := (popSum α x (ξ w) (ζ w) m s).toReal
  let F : Filtration ℝ≥0 mΩ :=
    ⟨enrichedFiltration α x ξ ζ, monotone_enrichedFiltration α x, enrichedFiltration_le h α x⟩
  let M (s : ℝ≥0) := μ[Z | F s]
  have hZm : Measurable fun w => genLimit α x (ξ w) (ζ w) m := measurable_genLimit h α x m
  have hfinZ' : (∫⁻ w, genLimit α x (ξ w) (ζ w) m ∂μ) ≠ ⊤ := by
    rw [lintegral_genLimit_lower h ha hm hx]; exact ENNReal.ofReal_ne_top
  have hiZ : Integrable Z μ := integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hfinZ'
  have hPm (s : ℝ≥0) : Measurable (P s) := (measurable_popSum h α x m s).ennreal_toReal
  have hMP (s : ℝ≥0) : M s =ᵐ[μ] P s := by
    filter_upwards [condExp_genLimit_eq_area_add_popSum_of_nonneg h ha hm hx hα hA s,
      ae_areaMeasure_finiteTime_eq_zero h ha hm hx hα hA] with w hw hz
    have hz' : A w {l | leafBirthTime α x (ξ w) (ζ w) l ≤ (s : ℝ≥0∞)} = 0 :=
      le_antisymm ((measure_mono fun l (hl : leafBirthTime α x (ξ w) (ζ w) l ≤ (s : ℝ≥0∞)) =>
        hl.trans_lt ENNReal.coe_lt_top).trans_eq hz) bot_le
    change μ[fun v => (genLimit α x (ξ v) (ζ v) m).toReal | enrichedFiltration α x ξ ζ s] w = _
    simpa only [hz', ENNReal.toReal_zero, zero_add] using hw
  -- `L¹` convergence along integer times.
  let δ (k : ℕ) := ∫⁻ w, edist (P k w) (Z w) ∂μ
  have hδ : Tendsto δ atTop (𝓝 0) := by
    let Fn : Filtration ℕ mΩ := ⟨fun n => enrichedFiltration α x ξ ζ (n : ℝ≥0),
      fun i j hij => monotone_enrichedFiltration α x (Nat.mono_cast hij),
      fun n => enrichedFiltration_le h α x n⟩
    have hFs : (⨆ n, Fn n) = ⨆ s, enrichedFiltration α x ξ ζ s := by
      refine le_antisymm (iSup_le fun n => le_iSup (enrichedFiltration α x ξ ζ) (n : ℝ≥0)) ?_
      refine iSup_le fun s => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact (monotone_enrichedFiltration α x hn).trans (le_iSup (fun n => Fn n) n)
    have h₀ := tendsto_eLpNorm_condExp (ℱ := Fn) (μ := μ) Z
    rw [hFs] at h₀
    refine h₀.congr fun n => ?_
    have hae : μ[Z | Fn n] - μ[Z | ⨆ s, enrichedFiltration α x ξ ζ s] =ᵐ[μ]
        fun w => P n w - Z w := by
      filter_upwards [hMP n, condExp_genLimit_iSup_eq h ha hm hx hα hA] with w h₁ h₂
      have h₁' : μ[Z | F n] w = P n w := h₁
      change μ[Z | F n] w - μ[Z | ⨆ s, enrichedFiltration α x ξ ζ s] w = P n w - Z w
      rw [h₁']
      exact congrArg (P n w - ·) h₂
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm
      (show AEStronglyMeasurable (fun w => P n w - Z w) μ from
        ((hPm n).sub hZm.ennreal_toReal).aestronglyMeasurable)]
    exact lintegral_congr fun w => (edist_eq_enorm_sub _ _).symm
  -- Maximal inequality for the oscillation after an integer time.
  have hmax (k : ℕ) (b : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
      μ {w | ∃ i, (k : ℝ≥0) ≤ r i ∧ b ≤ edist (P (r i) w) (P k w)} ≤ δ k / b := by
    let G (w : Ω) := |Z w - M k w|
    have hiD : Integrable (fun w => Z w - M k w) μ := hiZ.sub integrable_condExp
    have hiG : Integrable G μ := hiD.abs
    let X (s : ℝ≥0) (w : Ω) := ENNReal.ofReal (μ[G | F s] w)
    have hXm (s : ℝ≥0) : Measurable[F s, inferInstance] (X s) :=
      stronglyMeasurable_condExp.measurable.ennreal_ofReal
    have hXint (s : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[F s] B) :
        ∫⁻ w in B, X s w ∂μ = ENNReal.ofReal (∫ w in B, G w ∂μ) := by
      rw [← setIntegral_condExp (F.le s) hiG hB, ofReal_integral_eq_lintegral_ofReal
        integrable_condExp.integrableOn
        (ae_restrict_of_ae (condExp_nonneg (ae_of_all _ fun w => abs_nonneg _)))]
    have hstep : ∀ {s t : ℝ≥0} (_hst : s ≤ t) {B : Set Ω}, MeasurableSet[F s] B →
        (∫⁻ w in B, X t w ∂μ) ≤ ∫⁻ w in B, X s w ∂μ := fun hst B hB => by
      rw [hXint _ (F.mono hst B hB), hXint _ hB]
    have hX0 : ∫⁻ w, X k w ∂μ = δ k := by
      have h₁ := hXint (k : ℝ≥0) (B := univ) MeasurableSet.univ
      rw [Measure.restrict_univ] at h₁
      rw [h₁, ofReal_integral_eq_lintegral_ofReal hiG (ae_of_all _ fun w => abs_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [hMP k] with w hw
      change ENNReal.ofReal |Z w - M k w| = edist (P k w) (Z w)
      rw [hw, edist_dist, Real.dist_eq, abs_sub_comm]
    have hone (s : ℝ≥0) (hs : (k : ℝ≥0) ≤ s) : ∀ᵐ w ∂μ, edist (P s w) (P k w) ≤ X s w := by
      have h1 : μ[fun w => Z w - M k w | F s] =ᵐ[μ] fun w => M s w - M k w := by
        refine (condExp_sub hiZ integrable_condExp (F s)).trans ?_
        rw [condExp_of_stronglyMeasurable (F.le s) (stronglyMeasurable_condExp.mono (F.mono hs))
          integrable_condExp]
        rfl
      have h2 : μ[fun w => Z w - M k w | F s] ≤ᵐ[μ] μ[G | F s] :=
        condExp_mono hiD hiG (ae_of_all _ fun w => le_abs_self _)
      have h3 : μ[fun w => -(Z w - M k w) | F s] ≤ᵐ[μ] μ[G | F s] :=
        condExp_mono hiD.neg hiG (ae_of_all _ fun w => neg_le_abs _)
      have h4 : μ[fun w => -(Z w - M k w) | F s] =ᵐ[μ] -μ[fun w => Z w - M k w | F s] :=
        condExp_neg (fun w => Z w - M k w) (F s)
      filter_upwards [h1, h2, h3, h4, hMP s, hMP k] with w e1 e2 e3 e4 e5 e6
      have e1' : μ[fun w => Z w - M k w | F s] w = M s w - M k w := e1
      have e4' : μ[fun w => -(Z w - M k w) | F s] w = -μ[fun w => Z w - M k w | F s] w := e4
      rw [edist_dist, Real.dist_eq, ← e5, ← e6]
      refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, e1' ▸ e2⟩)
      have := e4' ▸ e3
      rw [e1'] at this
      linarith
    have hpt : ∀ᵐ w ∂μ, ∀ i, (k : ℝ≥0) ≤ r i →
        edist (P (r i) w) (P k w) ≤ X (max (r i) k) w := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : (k : ℝ≥0) ≤ r i
      · filter_upwards [hone (r i) hi] with w hw _
        rwa [max_eq_left hi]
      · exact ae_of_all _ fun w h => (hi h).elim
    have hU := mul_measure_iUnion_le_of_supermartingale F X hXm hstep b (k : ℝ≥0)
      (fun i => max (r i) k) (fun i => le_max_right _ _)
    rw [hX0, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbt)] at hU
    refine le_trans (measure_mono_ae ?_) hU
    filter_upwards [hpt] with w hw hbad
    obtain ⟨i, hi, hb⟩ := hbad
    exact mem_iUnion.mpr ⟨i, hb.trans (hw i hi)⟩
  -- The set of times where the oscillation stays large has measure zero.
  have hbad (j : ℕ) : μ {w | ∀ T : ℝ≥0, ∃ i, T ≤ r i ∧
      ((j : ℝ≥0∞) + 1)⁻¹ ≤ edist (P (r i) w) (Z w)} = 0 := by
    let ε : ℝ≥0∞ := ((j : ℝ≥0∞) + 1)⁻¹
    let b : ℝ≥0∞ := ε / 2
    have hε0 : ε ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
    have hεt : ε ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
    have hb0 : b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε0, by simp⟩
    have hbt : b ≠ ⊤ := ENNReal.div_ne_top hεt (by simp)
    have hbound (k : ℕ) : μ {w | ∀ T : ℝ≥0, ∃ i, T ≤ r i ∧ ε ≤ edist (P (r i) w) (Z w)} ≤
        δ k / b + δ k / b := by
      refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans
        (add_le_add (hmax k b hb0 hbt) (meas_ge_le_lintegral_div
          ((hPm k).edist hZm.ennreal_toReal).aemeasurable hb0 hbt)))
      obtain ⟨i, hi, hεi⟩ := hw (k : ℝ≥0)
      by_contra hne
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hne
      have h₁ := hne.1 i hi
      have h₂ := hne.2
      have hlt : edist (P (r i) w) (Z w) < ε := by
        calc
          _ ≤ edist (P (r i) w) (P k w) + edist (P k w) (Z w) := edist_triangle _ _ _
          _ < b + b := ENNReal.add_lt_add h₁ h₂
          _ = ε := ENNReal.add_halves ε
      exact (not_le.mpr hlt) hεi
    have hlim : Tendsto (fun k => δ k / b + δ k / b) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun k => δ k / b) atTop (𝓝 0) := by
        simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hδ (Or.inr hb0)
      simpa only [add_zero] using h₁.add h₁
    exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hall : ∀ᵐ w ∂μ, ∀ j : ℕ, ∃ T : ℝ≥0, ∀ i, T ≤ r i →
      edist (P (r i) w) (Z w) < ((j : ℝ≥0∞) + 1)⁻¹ := by
    refine ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (hbad j)
    simp only [mem_ofPred_eq, not_exists, not_forall, not_lt, exists_prop] at hw ⊢
    exact hw
  filter_upwards [hall] with w hw
  intro ε hε
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  obtain ⟨T, hT⟩ := hw j
  refine ⟨T, fun i hi => (hT i hi).trans_le (le_trans ?_ hj.le)⟩
  exact ENNReal.inv_le_inv.mpr le_self_add

end GrowthFragmentationMartingales.N26
