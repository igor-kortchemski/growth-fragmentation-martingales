/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.WatchHeightLimit
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGlue

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- Countable sequences of perimeter and height observations. -/
abbrev WatchData := (ℕ → ℕ) × (ℕ → ℕ)

/-- At a fixed peeling horizon the event testing the whole reciprocal
clock is determined by finitely many integer observations. -/
theorem measurableSet_watchBandEvent (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ)
    (d f b T ε : ℝ) (hd : 0 ≤ d) :
    MeasurableSet {u : WatchData |
      (∀ i ≤ ⌊(ℓ : ℝ)*d*T⌋₊, f ≤ (u.1 i : ℝ) / ℓ ∧ (u.1 i : ℝ) / ℓ ≤ b) ∧
      ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ ℓ d t u.1 u.2|} := by
  let K := ⌊(ℓ : ℝ)*d*T⌋₊
  let fobs (v : WatchData) (i : Fin (K+1)) := (v.1 i, v.2 i)
  let extend (x : Fin (K+1) → ℕ × ℕ) (i : ℕ) := if h : i ≤ K then x ⟨i,by omega⟩ else (0,0)
  let E (v : WatchData) : Prop :=
    (∀ i ≤ K, f ≤ (v.1 i : ℝ) / ℓ ∧ (v.1 i : ℝ) / ℓ ≤ b) ∧
    ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ ℓ d t v.1 v.2|
  have hE (u v : WatchData) (he : ∀ i ≤ K, (u.1 i,u.2 i) = (v.1 i,v.2 i)) : E u ↔ E v := by
    have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
        watchReciprocalError q γ ℓ d t u.1 u.2 = watchReciprocalError q γ ℓ d t v.1 v.2 := by
      have hk {s : ℝ} (hs : s ≤ T) : ⌊(ℓ : ℝ)*d*s⌋₊ ≤ K :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hs (by positivity))
      unfold watchReciprocalError
      rw [(Prod.mk.inj (he _ (hk ht.2))).2]
      congr 2
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [(Prod.mk.inj (he _ (hk (hs.2.trans ht.2)))).1]
    unfold E
    apply and_congr
    · exact forall_congr' (fun i => forall_congr' fun hi => by rw [(Prod.mk.inj (he i hi)).1])
    · exact exists_congr (fun t => and_congr_right fun ht => by rw [H t ht])
  let S : Set (Fin (K+1) → ℕ × ℕ) := {x | E (fun i => (extend x i).1,fun i => (extend x i).2)}
  have hm : Measurable fobs := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i.val).comp measurable_fst).prodMk ((measurable_pi_apply i.val).comp measurable_snd)
  have he : {u | E u} = fobs ⁻¹' S := by
    ext u
    apply hE
    intro i hi
    simp [fobs,extend,hi]
  rw [show {u : WatchData | _} = {u | E u} from rfl,he]
  exact S.to_countable.measurableSet.preimage hm

/-- The discrete inverse of the height observations is measurable at
each height. -/
theorem measurable_sampledWatchData (l : ℕ) (d t : ℝ≥0) :
    Measurable (fun u : WatchData => sampledPath d u.2 (fun i => (u.1 i : ℝ)/l) t) := by
  let k := ⌊d*t⌋₊
  let E (i : ℕ) : Set WatchData := {w | k ≤ w.2 i}
  have hE (i : ℕ) : MeasurableSet (E i) :=
    (measurableSet_le measurable_const measurable_id).preimage ((measurable_pi_apply i).comp measurable_snd)
  let hit (u : WatchData) := firstGE (fun i => (u.2 i : ℝ≥0)) k
  have hh : Measurable hit := by
    apply measurable_to_countable' fun i => ?_
    have he : {u | hit u = i} =
        (E i ∩ (⋂ j : Fin i, (E j)ᶜ)) ∪ (if i = 0 then (⋃ j, E j)ᶜ else ∅) := by
      ext u
      change hit u = i ↔ _
      by_cases h : ∃ j, u ∈ E j
      · have ht : ∃ j, (k : ℝ≥0) ≤ (u.2 j : ℝ≥0) := by exact_mod_cast h
        have hnone : u ∉ (⋃ j, E j)ᶜ := by
          obtain ⟨j,hj⟩ := h
          exact fun hn => hn (mem_iUnion.mpr ⟨j,hj⟩)
        have hright : u ∉ (if i = 0 then (⋃ j, E j)ᶜ else ∅) := by
          split <;> simp_all
        rw [mem_union,or_iff_left hright,mem_inter_iff,mem_iInter]
        refine ⟨fun hi => ⟨?_,fun j => ?_⟩,fun ⟨hi,hlt⟩ => ?_⟩
        · have hv := firstGE_spec ht
          change (k : ℝ≥0) ≤ (u.2 (hit u) : ℝ≥0) at hv
          rw [hi] at hv
          exact_mod_cast hv
        · have hj : j.val < hit u := hi.symm ▸ j.isLt
          have hv := lt_firstGE ht hj
          exact fun H => (not_le_of_gt hv) (by exact_mod_cast H)
        · apply le_antisymm (firstGE_le ht (by exact_mod_cast hi))
          by_contra! hlt'
          have hv := firstGE_spec ht
          exact hlt ⟨hit u,hlt'⟩ (by exact_mod_cast hv)
      · have ht : ¬ ∃ j, (k : ℝ≥0) ≤ (u.2 j : ℝ≥0) := by
          intro H
          obtain ⟨j,hj⟩ := H
          exact h ⟨j,by exact_mod_cast hj⟩
        have hzero : hit u = 0 := dite_eq_right ht
        have hnone : u ∈ (⋃ j, E j)ᶜ := fun H => h (mem_iUnion.mp H)
        have hi : u ∉ E i := fun hi => h ⟨i,hi⟩
        rw [hzero,mem_union,mem_inter_iff]
        by_cases hi' : i = 0
        · rw [ite_eq_left hi',hi']
          exact ⟨fun _ => Or.inr hnone,fun _ => rfl⟩
        · rw [ite_eq_right hi']
          exact ⟨fun H => (hi' H.symm).elim,fun H => H.elim (fun h => (hi h.1).elim)
            (fun h => h.elim)⟩
    change MeasurableSet {u | hit u = i}
    rw [he]
    have hm : MeasurableSet (if i = 0 then (⋃ j, E j)ᶜ else ∅) := by
      by_cases hi : i = 0
      · rw [ite_eq_left hi]
        exact (MeasurableSet.iUnion hE).compl
      · rw [ite_eq_right hi]
        exact MeasurableSet.empty
    exact (hE i |>.inter (MeasurableSet.iInter fun j : Fin i => (hE j.val).compl)).union hm
  have heval : Measurable (fun u : WatchData => (u.1 (hit u) : ℝ) / l) := by
    apply (measurable_of_countable (fun i : ℕ => (i : ℝ)/l)).comp
    apply measurable_to_countable' fun z => ?_
    have he : {u : WatchData | u.1 (hit u) = z} =
        ⋃ i : ℕ, {u | hit u = i} ∩ {u | u.1 i = z} := by
      ext u
      exact ⟨fun h => mem_iUnion.mpr ⟨hit u,rfl,h⟩,fun h => by
        obtain ⟨i,hi,hz⟩ := mem_iUnion.mp h
        change hit u = i at hi
        change u.1 (hit u) = z
        rwa [hi]⟩
    change MeasurableSet {u : WatchData | u.1 (hit u) = z}
    rw [he]
    exact MeasurableSet.iUnion fun i => (hh (measurableSet_singleton i)).inter
      ((show Measurable (fun u : WatchData => u.1 i) from (measurable_pi_apply i).comp measurable_fst)
        (measurableSet_singleton (z : ℕ)))
  have he : {u : WatchData | ∃ j, (k : ℝ≥0) ≤ (u.2 j : ℝ≥0)} = ⋃ j, E j := by
    ext u
    rw [mem_iUnion]
    exact ⟨fun ⟨j,h⟩ => ⟨j,by exact_mod_cast h⟩,fun ⟨j,h⟩ => ⟨j,by exact_mod_cast h⟩⟩
  exact Measurable.ite (he.symm ▸ MeasurableSet.iUnion hE) heval measurable_const

/-- Skorokhod representation retaining the observable watch data and the
standard Borel input of the limiting driver. -/
theorem exists_watchData_input_coupling {V Ω : Type*} [MeasurableSpace V]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (law : ℕ → Measure V) (hprob : ∀ n, IsProbabilityMeasure (law n))
    (W : V → WatchData) (hW : ∀ n, AEMeasurable W (law n))
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path}
    (p : ℕ → ℕ) (a : ℕ → ℝ≥0)
    (h : TendstoInLaw atTop law
      (fun n v => meshPath (a n) (fun i => ((W v).1 i : ℝ) / p n)) ν X) :
    ∃ μ : Measure (unitInterval × Ω), IsProbabilityMeasure μ ∧ MeasurePreserving Prod.snd μ ν ∧
      ∃ m : ℕ → unitInterval × Ω → WatchData,
        (∀ n, Measurable (m n)) ∧ (∀ n, μ.map (m n) = (law n).map W) ∧
        ∀ᵐ w ∂μ, J1Tendsto
          (fun n => meshPath (a n) (fun i => ((m n w).1 i : ℝ) / p n)) (X w.2) := by
  let μ n := (law n).map W
  let (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (hW n)).mpr (hprob n)
  let Y n (w : WatchData) := meshPath (a n) (fun i => (w.1 i : ℝ) / p n)
  have hYm (n : ℕ) (t : ℝ≥0) : Measurable (fun w => Y n w t) :=
    (measurable_of_countable (fun i : ℕ => (i : ℝ) / p n)).comp
      ((measurable_pi_apply ⌊a n*t⌋₊).comp measurable_fst)
  have hY (n : ℕ) (w : WatchData) : IsCadlag (Y n w) :=
    K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (fun i => (w.1 i : ℝ) / p n)
  have hL : TendstoInLaw atTop μ Y ν X := by
    refine ⟨fun n => ⟨fun t => (hYm n t).aemeasurable,aemeasurable_const⟩,
      h.2.1,fun n => ae_of_all _ (hY n),h.2.2.2.1,?_⟩
    intro F hF hb hc
    apply (h.2.2.2.2 F hF hb hc).congr
    intro n
    symm
    exact integral_map (hW n) ((hF.comp ((measurable_pi_iff.mpr (hYm n)).prodMk
      measurable_const)).aestronglyMeasurable)
  obtain ⟨P,hP,hPr,m,hm,hconv⟩ := Lemma17Node.exists_input_driver_coupling hL
  exact ⟨P,hP,hPr,m,fun n => (hm n).measurable,fun n => (hm n).map_eq,hconv⟩

end GrowthFragmentationMartingales.T68
