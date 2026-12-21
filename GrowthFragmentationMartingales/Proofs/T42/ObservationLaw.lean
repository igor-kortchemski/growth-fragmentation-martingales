/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TiltedCylinder
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations

public section

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- All cell paths and the coordinates of the selected leaf. -/
abbrev TaggedCells := (Ulam → Path) × (ℕ → ℕ)

@[expose] noncomputable def observe {Ω : Type*} (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (p : Ω × (ℕ → ℕ)) : TaggedCells :=
  (cell α x (ξ p.1) (ζ p.1), p.2)

theorem measurable_observe {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {μ : Measure Ω}
    (h : IsCellDriving c ξ ζ μ) (α x : ℝ) : Measurable (observe α x ξ ζ) :=
  ((Measurable.of_eval fun u => Measurable.of_eval (N20.measurable_cell_eval h α x u)).comp
    measurable_fst).prodMk measurable_snd

private def reveal (n : ℕ) (p : TaggedCells) :
    ({u : Ulam // u.length ≤ n} → Path) × (Fin (n + 1) → ℕ) :=
  (fun u => p.1 u, fun i => p.2 i)

@[instance_reducible] private def revealSpace (n : ℕ) : MeasurableSpace TaggedCells :=
  MeasurableSpace.comap (reveal n) inferInstance

private theorem measurable_reveal (n : ℕ) : Measurable (reveal n) :=
  (Measurable.of_eval fun u => (measurable_pi_apply u.1).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd)

private theorem monotone_revealSpace : Monotone revealSpace := by
  intro m n hmn
  let R (p : ({u : Ulam // u.length ≤ n} → Path) × (Fin (n + 1) → ℕ)) :
      ({u : Ulam // u.length ≤ m} → Path) × (Fin (m + 1) → ℕ) :=
    (fun u => p.1 ⟨u.1, u.2.trans hmn⟩, fun i => p.2 ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ hmn)⟩)
  have hR : Measurable R :=
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
      (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)
  change MeasurableSpace.comap (R ∘ reveal n) inferInstance ≤
    MeasurableSpace.comap (reveal n) inferInstance
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hR.comap_le

private theorem iSup_revealSpace : (⨆ n, revealSpace n) = (inferInstance : MeasurableSpace TaggedCells) := by
  apply le_antisymm (iSup_le fun n => (measurable_reveal n).comap_le)
  let m₀ : MeasurableSpace TaggedCells := inferInstance
  let m := ⨆ n, revealSpace n
  have hr (n : ℕ) : Measurable[m] (reveal n) := Measurable.of_comap_le (le_iSup revealSpace n)
  have hm : @Measurable TaggedCells TaggedCells m m₀ (fun p => (p.1, p.2)) := by
    let := m
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro u
      exact (measurable_pi_apply (⟨u, le_rfl⟩ : {v : Ulam // v.length ≤ u.length})).comp
        (hr u.length).fst
    · apply Measurable.of_eval
      intro i
      exact (measurable_pi_apply (Fin.last i)).comp (hr i).snd
  change m₀ ≤ m
  simpa only [show (fun p : TaggedCells => (p.1, p.2)) = id from rfl,
    MeasurableSpace.comap_id] using hm.comap_le

private theorem measurable_cellPrefix_generation {Ω : Type*} [MeasurableSpace Ω]
    (α x : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) :
    Measurable[genFiltration α x ξ ζ n]
      (fun w (u : {u : Ulam // u.length ≤ n}) => cell α x (ξ w) (ζ w) u) := by
  have he (u : {u : Ulam // u.length ≤ n}) (t : ℝ≥0) : Measurable[genFiltration α x ξ ζ n]
      (fun w => cell α x (ξ w) (ζ w) u t) := measurable_cell_eval_generation u.2 t
  let := genFiltration α x ξ ζ n
  exact Measurable.of_eval fun u => Measurable.of_eval (he u)

/-- The tilted law on all cell observations and the chosen leaf is determined
by the untilted law of the cell observations. -/
theorem map_taggedCells_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {α x q : ℝ} {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {P' : Measure (Ω' × (ℕ → ℕ))}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hP : IsTiltedLaw α x ξ ζ μ q P) (hP' : IsTiltedLaw α x ξ' ζ' μ' q P')
    (hμ : μ.map (fun w => cell α x (ξ w) (ζ w)) =
      μ'.map (fun w => cell α x (ξ' w) (ζ' w))) :
    P.map (observe α x ξ ζ) = P'.map (observe α x ξ' ζ') := by
  let L := P.map (observe α x ξ ζ)
  let L' := P'.map (observe α x ξ' ζ')
  have hfin (n : ℕ) : L.map (reveal n) = L'.map (reveal n) := by
    apply Measure.ext_prod
    intro A B hA hB
    let f : Ω → {u : Ulam // u.length ≤ n} → Path := fun w u => cell α x (ξ w) (ζ w) u
    let f' : Ω' → {u : Ulam // u.length ≤ n} → Path := fun w u => cell α x (ξ' w) (ζ' w) u
    have hm := measurable_cellPrefix_generation α x ξ ζ n
    have hm' := measurable_cellPrefix_generation α x ξ' ζ' n
    have hΓ := hm hA
    have hΓ' := hm' hA
    let T (a : Fin (n + 1) → ℕ) := (List.ofFn a).reverse
    let C (a : B) : Set (Fin (n + 1) → ℕ) := {a.1}
    have hd : Pairwise (Disjoint on C) := fun _ _ hab =>
      disjoint_singleton.mpr (Subtype.val_injective.ne hab)
    have hB' : (⋃ a, C a) = B := by ext a; simp [C]
    have htest (a : Fin (n + 1) → ℕ) :
        (fun ℓ : ℕ → ℕ => fun i : Fin (n + 1) => ℓ i) ⁻¹' {a} =
          {ℓ | leafAncestor ℓ (n + 1) = T a} := by
      ext l
      change ((fun i : Fin (n + 1) => l i) = a) ↔
        (List.ofFn fun i : Fin (n + 1) => l i).reverse = (List.ofFn a).reverse
      simp only [List.reverse_inj, List.ofFn_injective.eq_iff]
    have hrect (a : Fin (n + 1) → ℕ) :
        L.map (reveal n) (A ×ˢ {a}) = L'.map (reveal n) (A ×ˢ {a}) := by
      rw [show L.map (reveal n) = P.map (reveal n ∘ observe α x ξ ζ) from
        Measure.map_map (measurable_reveal n) (measurable_observe h α x),
        show L'.map (reveal n) = P'.map (reveal n ∘ observe α x ξ' ζ') from
        Measure.map_map (measurable_reveal n) (measurable_observe h' α x),
        Measure.map_apply ((measurable_reveal n).comp (measurable_observe h α x))
          (hA.prod (measurableSet_singleton a)),
        Measure.map_apply ((measurable_reveal n).comp (measurable_observe h' α x))
          (hA.prod (measurableSet_singleton a))]
      change P ((f ⁻¹' A) ×ˢ ((fun ℓ => fun i : Fin (n + 1) => ℓ i) ⁻¹' {a})) =
        P' ((f' ⁻¹' A) ×ˢ ((fun ℓ => fun i : Fin (n + 1) => ℓ i) ⁻¹' {a}))
      have hv : (T a).length = n + 1 := by simp [T]
      rw [htest a, hP n (f ⁻¹' A) hΓ (T a) hv, hP' n (f' ⁻¹' A) hΓ' (T a) hv,
        ← lintegral_indicator (genFiltration_le h n _ hΓ),
        ← lintegral_indicator (genFiltration_le h' n _ hΓ')]
      let F (d : Ulam → Path) :=
        ((fun d' : Ulam → Path => fun u : {u : Ulam // u.length ≤ n} => d' u.1) ⁻¹' A).indicator
          (fun d' => N20.birthWeight q (d' (T a) 0)) d
      have hF : Measurable F := ((N20.measurable_birthWeight q).comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply (T a)))).indicator
          ((Measurable.of_eval fun u => measurable_pi_apply u.1) hA)
      have hd := Measurable.of_eval fun u => Measurable.of_eval (N20.measurable_cell_eval h α x u)
      have hd' := Measurable.of_eval fun u => Measurable.of_eval (N20.measurable_cell_eval h' α x u)
      change ENNReal.ofReal (x ^ (-q)) * (∫⁻ w, F (cell α x (ξ w) (ζ w)) ∂μ) =
        ENNReal.ofReal (x ^ (-q)) * (∫⁻ w, F (cell α x (ξ' w) (ζ' w)) ∂μ')
      rw [← lintegral_map hF hd, ← lintegral_map hF hd', hμ]
    rw [← hB', prod_iUnion, measure_iUnion, measure_iUnion]
    · exact tsum_congr fun a => hrect a
    · exact fun a b hab => (hd hab).set_prod_right A A
    · exact fun a => hA.prod (measurableSet_singleton a.1)
    · exact fun a b hab => (hd hab).set_prod_right A A
    · exact fun a => hA.prod (measurableSet_singleton a.1)
  have he (n : ℕ) (s : Set TaggedCells) (hs : MeasurableSet[revealSpace n] s) : L s = L' s := by
    obtain ⟨A, hA, rfl⟩ := hs
    rw [← Measure.map_apply (measurable_reveal n) hA, ← Measure.map_apply (measurable_reveal n) hA, hfin]
  apply ext_of_generate_finite (⋃ n, {s | MeasurableSet[revealSpace n] s})
  · exact iSup_revealSpace.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet revealSpace).symm
  · intro s hs t ht _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    obtain ⟨m, hm⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨max n m, (monotone_revealSpace (le_max_left n m) _ hn).inter
      (monotone_revealSpace (le_max_right n m) _ hm)⟩
  · intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    exact he n s hn
  · exact he 0 univ MeasurableSet.univ

end GrowthFragmentationMartingales.N21
