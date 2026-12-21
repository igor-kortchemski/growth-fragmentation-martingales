/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RestartFamily
public import GrowthFragmentationMartingales.Proofs.T42.SwitchRows

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

/-- Split the fresh rows into the tagged, early, and late blocks. -/
theorem map_freshSwitchRows {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : SwitchSlot => ν)).map
      (fun D => ((D .tagged, fun j => D (.early j)), fun j => D (.late j))) =
      (ν.prod (Measure.infinitePi fun _ : ℕ => ν)).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  let Q : Measure (SwitchSlot → E) := Measure.infinitePi fun _ => ν
  let V : Measure (ℕ → E) := Measure.infinitePi fun _ => ν
  let X (D : SwitchSlot → E) := D SwitchSlot.tagged
  let Y (D : SwitchSlot → E) (j : ℕ) := D (.early j)
  let Z (D : SwitchSlot → E) (j : ℕ) := D (.late j)
  have hD (k : SwitchSlot) : Measurable (fun (D : SwitchSlot → E) => D k) := measurable_pi_apply k
  have hI : iIndepFun (fun k (D : SwitchSlot → E) => D k) Q :=
    iIndepFun_infinitePi (X := fun _ e => e) (fun _ => measurable_id)
  have hX : Measurable X := hD _
  have hY : Measurable Y := measurable_pi_iff.mpr fun k => hD _
  have hZ : Measurable Z := measurable_pi_iff.mpr fun k => hD _
  have hXY : IndepFun X Y Q := by
    let A : Set SwitchSlot := {SwitchSlot.tagged}
    let B : Set SwitchSlot := range SwitchSlot.early
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun z hz => by
      change z = .tagged at hz
      subst z
      rintro ⟨j, hj⟩
      cases hj
    exact (hI.indepFun_set A B hAB hD).comp (measurable_pi_apply ⟨.tagged, rfl⟩)
      (measurable_pi_iff.mpr fun j => measurable_pi_apply ⟨.early j, mem_range_self j⟩)
  have hXZ : IndepFun (fun D => (X D, Y D)) Z Q := by
    let A : Set SwitchSlot := {SwitchSlot.tagged} ∪ range SwitchSlot.early
    let B : Set SwitchSlot := range SwitchSlot.late
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun z hz h => by
      obtain ⟨k, rfl⟩ := h
      rcases hz with h | ⟨j, h⟩ <;> cases h
    exact (hI.indepFun_set A B hAB hD).comp
      ((measurable_pi_apply ⟨.tagged, Or.inl rfl⟩).prodMk
        (measurable_pi_iff.mpr fun j => measurable_pi_apply ⟨.early j, Or.inr (mem_range_self j)⟩))
      (measurable_pi_iff.mpr fun j => measurable_pi_apply ⟨.late j, mem_range_self j⟩)
  have hYL : Q.map Y = V := Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => SwitchSlot.early.inj h)
  have hZL : Q.map Z = V := Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => SwitchSlot.late.inj h)
  change Q.map (fun D => ((X D, Y D), Z D)) = (ν.prod V).prod V
  rw [hXZ.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hYL, hZL]
  rw [show Q.map X = ν from Measure.infinitePi_map_eval _ _]

theorem measurable_assembleDrivers :
    Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => assembleDrivers p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro u
  cases u with
  | nil => exact measurable_fst
  | cons k v =>
    let j := (k :: v).getLast (by simp)
    let u := (k :: v).dropLast
    change Measurable (fun p : KilledDriver × (ℕ → DrivingArray) => p.2 j u)
    exact (measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd)

/-- Combining the restarted root and its fresh daughter rows gives the
ordinary full driving-array law. -/
theorem map_assembleDrivers {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) :
    ((μ.map (fun w => drivingArray hξ w [])).prod
      (Measure.infinitePi fun _ : ℕ => μ.map (drivingArray hξ))).map
      (fun p => assembleDrivers p.1 p.2) = μ.map (drivingArray hξ) := by
  rw [← map_root_daughterArrays hξ, Measure.map_map measurable_assembleDrivers]
  · congr 1
    funext w u
    cases u with
    | nil => rfl
    | cons k v =>
      have hn : k :: v ≠ [] := by simp
      change assembleDrivers (drivingArray hξ w []) (fun j a => drivingArray hξ w (a ++ [j]))
        (k :: v) = drivingArray hξ w (k :: v)
      rw [← List.dropLast_append_getLast hn, assembleDrivers_append]
  · exact ((measurable_pi_apply []).comp (measurable_drivingArray hξ)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u =>
        (measurable_pi_apply (u ++ [j])).comp (measurable_drivingArray hξ))

/-- The restarted mother with her fresh late rows, the tagged subtree, and
the early rows are independent ordinary driving arrays. -/
theorem map_freshSwitchTrees {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) :
    let Q := μ.map (fun w => drivingArray hξ w [])
    let M := μ.map (drivingArray hξ)
    (Q.prod (Measure.infinitePi fun _ : SwitchSlot => M)).map
      (fun p => (assembleDrivers p.1 (fun j => p.2 (.late j)), p.2 .tagged, fun j => p.2 (.early j))) =
      M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)) := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let Q := μ.map (fun w => drivingArray hξ w [])
  let M := μ.map (drivingArray hξ)
  let V : Measure (ℕ → DrivingArray) := Measure.infinitePi fun _ => M
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  let split (D : SwitchSlot → DrivingArray) := ((D .tagged, fun j => D (.early j)), fun j => D (.late j))
  have hs : Measurable split :=
    ((measurable_pi_apply SwitchSlot.tagged).prodMk (measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (SwitchSlot.early j))).prodMk (measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (SwitchSlot.late j))
  let old := DrivingArray × (ℕ → DrivingArray)
  let late := ℕ → DrivingArray
  let swap (p : old × late) : late × old := p.swap
  have hswap : Measurable swap := measurable_swap
  let out (p : (KilledDriver × late) × old) := (assembleDrivers p.1.1 p.1.2, p.2)
  have ho : Measurable out := (measurable_assembleDrivers.comp measurable_fst).prodMk measurable_snd
  change ((Q.prod (Measure.infinitePi fun _ : SwitchSlot => M)).map
    (((out ∘ (MeasurableEquiv.prodAssoc : ((KilledDriver × late) × old) ≃ᵐ _).symm) ∘
      Prod.map id swap) ∘ Prod.map id split)) = M.prod (M.prod V)
  rw [← Measure.map_map ((ho.comp (MeasurableEquiv.prodAssoc :
    ((KilledDriver × late) × old) ≃ᵐ _).symm.measurable).comp (measurable_id.prodMap hswap))
    (measurable_id.prodMap hs),
    ← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id, map_freshSwitchRows,
    ← Measure.map_map (ho.comp (MeasurableEquiv.prodAssoc :
      ((KilledDriver × late) × old) ≃ᵐ _).symm.measurable) (measurable_id.prodMap hswap),
    ← Measure.map_prod_map _ _ measurable_id hswap, Measure.map_id]
  change ((Q.prod (((M.prod V).prod V).map Prod.swap)).map
    (out ∘ (MeasurableEquiv.prodAssoc : ((KilledDriver × late) × old) ≃ᵐ _).symm)) = _
  let a : ((KilledDriver × late) × old) ≃ᵐ (KilledDriver × (late × old)) :=
    MeasurableEquiv.prodAssoc
  have hc : (out ∘ a.symm) ∘ a = out := funext fun p => congrArg out (a.symm_apply_apply p)
  rw [Measure.prod_swap, ← Measure.prodAssoc_prod]
  change (((Q.prod V).prod (M.prod V)).map a).map (out ∘ a.symm) = _
  rw [Measure.map_map (ho.comp a.symm.measurable) a.measurable, hc]
  change (((Q.prod V).prod (M.prod V)).map (Prod.map (fun p => assembleDrivers p.1 p.2) id)) = _
  rw [← Measure.map_prod_map _ _ measurable_assembleDrivers measurable_id, Measure.map_id,
    map_assembleDrivers hξ]

end GrowthFragmentationMartingales.N21
