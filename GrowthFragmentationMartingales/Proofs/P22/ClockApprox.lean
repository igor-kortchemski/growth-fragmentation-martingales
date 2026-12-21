/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.CellJumps
public import GrowthFragmentationMartingales.Proofs.P22.DriverRestart
public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations (clock lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N5


theorem measurable_dloc_clock (γ : ℝ) (r : ℝ≥0) :
    Measurable (fun f : DLoc => clock γ f.1 r) :=
  (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock
    (fun f : DLoc => f.2) DLoc.measurable_eval γ).comp (measurable_id.prodMk measurable_const)

theorem measurable_dloc_inverseClock (γ : ℝ) (u : ℝ≥0) :
    Measurable (fun f : DLoc => inverseClock γ f.1 u) :=
  (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_inverseClock
    (fun f : DLoc => f.2) DLoc.measurable_eval γ).comp (measurable_id.prodMk measurable_const)

theorem measurable_dloc_lampertiTotal (α : ℝ) :
    Measurable (fun p : ℝ≥0∞ × DLoc => lampertiTotal α p.2.1 p.1) := by
  have he (p : ℝ≥0∞ × DLoc) :
      lampertiTotal α p.2.1 p.1 = if p.1 = ⊤ then lifetime (-α) p.2.1 else
        clock (-α) p.2.1 p.1.toNNReal := by
    split_ifs with h
    · simp [h]
    · exact lampertiTotal_eq_clock h
  simp_rw [he]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_ ?_
  · exact (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_lifetime
      (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp measurable_snd
  · exact (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock
      (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp measurable_fst))

theorem measurable_dloc_cellProcess {x : ℝ} (hx : 0 < x) (α : ℝ) (t : ℝ≥0) :
    Measurable (fun p : ℝ≥0∞ × DLoc => cellProcess α x p.2.1 p.1 t) := by
  have he : (fun p : ℝ≥0∞ × DLoc => cellProcess α x p.2.1 p.1 t) =
      fun p => if ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α p.2.1 p.1 then
        x * Real.exp (p.2.1 (inverseClock (-α) p.2.1 (clockScale α x * t))) else 0 := by
    funext p
    exact cellProcess_eq_inverse p.2.2 hx t
  rw [he]
  have hi := measurable_dloc_inverseClock (-α) (clockScale α x * t)
  exact (measurable_const.mul (DLoc.measurable_eval₂.comp
    (measurable_snd.prodMk (hi.comp measurable_snd))).exp).ite
    (measurableSet_lt measurable_const (measurable_dloc_lampertiTotal α)) measurable_const

theorem clock_driverPrefix (f : DLoc) {b r : ℝ≥0} (hr : r ≤ b) (γ : ℝ) :
    clock γ (driverPrefix b f).1 r = clock γ f.1 r := by
  unfold clock
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) r))] with s hs
  have hm : s.toNNReal ≤ b :=
    (NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hs.1.le] using hs.2)).trans hr
  change ENNReal.ofReal (Real.exp (γ * f.1 (min s.toNNReal b))) = _
  rw [min_eq_left hm]

/-- At a physical time whose clock reading precedes `b`, a surviving cell agrees with
the unkilled cell constructed from the driver stopped at `b`. -/
theorem cellProcess_eq_prefix {α x : ℝ} (hx : 0 < x) (f : DLoc) {ζ : ℝ≥0∞} {b : ℝ≥0}
    {t : ℝ≥0} (ht : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) f.1 b)
    (hb : (b : ℝ≥0∞) < ζ) :
    cellProcess α x f.1 ζ t = cellProcess α x (driverPrefix b f).1 ⊤ t := by
  have halive := ht.trans ((clock_lt_lampertiTotal_iff f.2 b).mpr hb)
  have halive' : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal α (driverPrefix b f).1 ⊤ := by
    rw [lampertiTotal_top]
    exact ht.trans (clock_driverPrefix f le_rfl (-α) ▸ clock_lt_lifetime (driverPrefix b f).2 b)
  rw [cellProcess_eq_inverse f.2 hx, ite_eq_left halive,
    cellProcess_eq_inverse (driverPrefix b f).2 hx, ite_eq_left halive']
  let r := inverseClock (-α) f.1 (clockScale α x * t)
  have hc : clock (-α) f.1 r = ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) :=
    clock_inverseClock f.2 (inverseClock_lt_lifetime f.2 halive)
  have hr : r < b := (strictMono_clock f.2).lt_iff_lt.mp (hc.symm ▸ ht)
  have hi : inverseClock (-α) (driverPrefix b f).1 (clockScale α x * t) = r :=
    inverseClock_eq_of_clock_eq (driverPrefix b f).2
      (inverseClock_lt_lifetime (driverPrefix b f).2 halive')
      ((clock_driverPrefix f hr.le _).trans hc)
  rw [hi]
  change x * Real.exp (f.1 r) = x * Real.exp (f.1 (min r b))
  rw [min_eq_left hr.le]

/-- Equally spaced Lévy times of mesh `1 / (n+1)`. -/
noncomputable def clockGrid (n k : ℕ) : ℝ≥0 := k / ((n : ℝ≥0) + 1)

theorem clockGrid_mono (n : ℕ) : Monotone (clockGrid n) :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- The clock first strictly exceeds `u` on this grid between indices `k` and `k+1`. -/
def gridCrossing (γ : ℝ) (u : ℝ≥0) (n k : ℕ) (f : DLoc) : Prop :=
  clock γ f.1 (clockGrid n k) ≤ (u : ℝ≥0∞) ∧ (u : ℝ≥0∞) < clock γ f.1 (clockGrid n (k + 1))

theorem measurableSet_gridCrossing (γ : ℝ) (u : ℝ≥0) (n k : ℕ) :
    MeasurableSet {f : DLoc | gridCrossing γ u n k f} :=
  (measurableSet_le (measurable_dloc_clock γ (clockGrid n k)) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_dloc_clock γ (clockGrid n (k + 1))))

theorem gridCrossing_prefix (γ : ℝ) (u : ℝ≥0) (n k : ℕ) (f : DLoc) :
    gridCrossing γ u n k (driverPrefix (clockGrid n (k + 1)) f) ↔ gridCrossing γ u n k f := by
  unfold gridCrossing
  rw [clock_driverPrefix f (clockGrid_mono n (Nat.le_succ k)), clock_driverPrefix f le_rfl]

theorem gridCrossing_iff {γ : ℝ} {u : ℝ≥0} {f : DLoc} (hu : (u : ℝ≥0∞) < lifetime γ f.1)
    (n k : ℕ) :
    gridCrossing γ u n k f ↔
      ⌊inverseClock γ f.1 u * ((n : ℝ≥0) + 1)⌋₊ = k := by
  rw [gridCrossing, ← clock_inverseClock f.2 hu, (strictMono_clock f.2).le_iff_le,
    (strictMono_clock f.2).lt_iff_lt, Nat.floor_eq_iff (by positivity)]
  unfold clockGrid
  rw [div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  simp

/-- The upper grid endpoint converges from the right to the inverse time. -/
theorem clockGrid_tendsto_right (s : ℝ≥0) :
    Tendsto (fun n => clockGrid n (⌊s * ((n : ℝ≥0) + 1)⌋₊ + 1)) atTop (𝓝[>] s) := by
  have hl (n : ℕ) : s < clockGrid n (⌊s * ((n : ℝ≥0) + 1)⌋₊ + 1) := by
    unfold clockGrid
    rw [lt_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hu (n : ℕ) : clockGrid n (⌊s * ((n : ℝ≥0) + 1)⌋₊ + 1) ≤
      s + 1 / ((n : ℝ≥0) + 1) := by
    unfold clockGrid
    rw [Nat.cast_add, Nat.cast_one, add_div]
    gcongr
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall hl⟩
  have hb : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 s) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := s)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => (hl n).le) hu

end GrowthFragmentationMartingales.N5
