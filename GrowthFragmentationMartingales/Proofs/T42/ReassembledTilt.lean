/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.FixedMotherTilt

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- One driver array and a leaf in that tree. -/
abbrev TaggedTree (E : Type*) := (Ulam → E) × (ℕ → ℕ)

/-- Independent samples used for reassembly at a prescribed first daughter:
the root, the other daughter arrays, and the tilted selected daughter. -/
abbrev ReassemblyInput (E : Type*) := E × ((ℕ → Ulam → E) × TaggedTree E)

/-- Reassemble the full tree by inserting the tilted daughter array at
the selected index and extend the leaf by that choice. -/
@[expose] def reassembleTaggedTree {E : Type*} (j : ℕ) (p : ReassemblyInput E) : TaggedTree E :=
  (assembleTreeSamples p.1 (fun k => if k = j then p.2.2.1 else p.2.1 k),
    prependTag j p.2.2.2)

theorem measurable_reassembleTaggedTree {E : Type*} [MeasurableSpace E] (j : ℕ) :
    Measurable (reassembleTaggedTree (E := E) j) := by
  have hd : Measurable (fun p : ReassemblyInput E => fun k =>
      if k = j then p.2.2.1 else p.2.1 k) := by
    apply measurable_pi_iff.mpr
    intro k
    by_cases h : k = j
    · simp only [h, ite_true]
      exact measurable_snd.snd.fst
    · simp only [h, ite_false]
      exact (measurable_pi_apply k).comp measurable_snd.fst
  exact (measurable_assembleTreeSamples.comp (measurable_fst.prodMk hd)).prodMk
    (measurable_prependTag.comp (measurable_const.prodMk measurable_snd.snd.snd))

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
  {c : Characteristics}

/-- The probability experiment sampling a birth-biased root and replacing
only the tagged daughter row by a fresh tilted tree. -/
noncomputable def reassembledTilt (hξ : IsDriver c ξ ζ μ) (α : ℝ) (x : PositiveMass)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) : Measure (TaggedTree E) :=
  let M := Measure.infinitePi fun _ : Ulam => μ
  let Q := Measure.infinitePi fun _ : ℕ => M
  let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
  let R := μ.prod (Q.prod T)
  (ENNReal.ofReal (x.1 ^ q))⁻¹ • Measure.sum (fun j : ℕ =>
    (R.withDensity (fun p => N20.daughterBirthWeight α q x.1 (N4.driverPath hξ p.1, ζ p.1) j)).map
      (reassembleTaggedTree j))

/-- Integral of an arbitrary test in the reassembled experiment. -/
theorem lintegral_reassembledTilt (hξ : IsDriver c ξ ζ μ) (α : ℝ) (x : PositiveMass)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {F : TaggedTree E → ℝ≥0∞} (hF : Measurable F) :
    let M := Measure.infinitePi fun _ : Ulam => μ
    let Q := Measure.infinitePi fun _ : ℕ => M
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    (∫⁻ p, F p ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ * ∑' j, ∫⁻ d, ∫⁻ D,
        N20.daughterBirthWeight α q x.1 (N4.driverPath hξ d, ζ d) j *
          (∫⁻ p, F (reassembleTaggedTree j (d, D, p)) ∂T) ∂Q ∂μ := by
  let := hξ.isProbabilityMeasure
  let := (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  rw [reassembledTilt, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro j
  let M := Measure.infinitePi fun _ : Ulam => μ
  let Q := Measure.infinitePi fun _ : ℕ => M
  let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
  let W (d : E) := N20.daughterBirthWeight α q x.1 (N4.driverPath hξ d, ζ d) j
  let G (p : ReassemblyInput E) := F (reassembleTaggedTree j p)
  have hG : Measurable G := hF.comp (measurable_reassembleTaggedTree j)
  have hW : Measurable W :=
    (N20.measurable_daughterBirthWeight α q).comp
      (measurable_const.prodMk
        (((N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime).prodMk measurable_const))
  rw [lintegral_map hF (measurable_reassembleTaggedTree j)]
  change (∫⁻ p, G p ∂(μ.prod (Q.prod T)).withDensity (W ∘ Prod.fst)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hW.comp measurable_fst) hG,
    lintegral_prod _ ((hW.comp measurable_fst).mul hG).aemeasurable]
  apply lintegral_congr
  intro d
  let A (p : (ℕ → Ulam → E) × TaggedTree E) := W d * G (d, p)
  have hA : Measurable A := measurable_const.mul (hG.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ p, A p ∂(Q.prod T)) = _
  rw [lintegral_prod _ hA.aemeasurable]
  apply lintegral_congr
  intro D
  have hT : Measurable (fun p => G (d, D, p)) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact lintegral_const_mul _ hT

theorem lintegral_replaceTreeSample {A : Type*} [MeasurableSpace A] (M : Measure A)
    [IsProbabilityMeasure M] (j : ℕ) {F : (ℕ → A) → ℝ≥0∞} (hF : Measurable F) :
    let Q := Measure.infinitePi fun _ : ℕ => M
    (∫⁻ D, ∫⁻ W, F (fun k => if k = j then W else D k) ∂M ∂Q) = ∫⁻ D, F D ∂Q := by
  let Q := Measure.infinitePi fun _ : ℕ => M
  let update (p : A × (ℕ → A)) (k : ℕ) := if k = j then p.1 else p.2 k
  have hu : Measurable update := measurable_pi_iff.mpr fun k => by
    by_cases hk : k = j
    · simp only [update, hk, ite_true]
      exact measurable_fst
    · simp only [update, hk, ite_false]
      exact (measurable_pi_apply k).comp measurable_snd
  change (∫⁻ D, ∫⁻ W, (F ∘ update) (W, D) ∂M ∂Q) = _
  rw [← lintegral_prod_symm _ (hF.comp hu).aemeasurable]
  change (∫⁻ p, F (update p) ∂(M.prod Q)) = _
  rw [← lintegral_map hF hu, map_replaceTreeSample M j]

/-- The selected first address is identified by the last coordinate of a
nonempty leaf prefix. -/
theorem leafAncestor_prependTag_eq_iff {n j k : ℕ} {u : Ulam} (ℓ : ℕ → ℕ) :
    leafAncestor (prependTag j ℓ) (n + 1) = u ++ [k] ↔ j = k ∧ leafAncestor ℓ n = u := by
  rw [leafAncestor_prependTag]
  constructor
  · intro h
    have hh := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hh
    exact ⟨hh.1, List.reverse_injective hh.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- All tilted generation cylinders of the reassembled tree have the correct
genealogical density. -/
theorem lintegral_reassembledTilt_cylinder (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (u : Ulam) (j : ℕ) {F : (Ulam → E) → ℝ≥0∞}
    (hF : Measurable[genFiltration α x.1 (fun W v => ξ (W v)) (fun W v => ζ (W v)) u.length] F) :
    (∫⁻ p in {p | leafAncestor p.2 (u.length + 1) = u ++ [j]}, F p.1 ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ * ∫⁻ W,
        N20.birthWeight q (cell α x.1 (fun v => ξ (W v)) (fun v => ζ (W v)) (u ++ [j]) 0) *
          F W ∂(Measure.infinitePi fun _ : Ulam => μ) := by
  classical
  let := hξ.isProbabilityMeasure
  let M := Measure.infinitePi fun _ : Ulam => μ
  let Q := Measure.infinitePi fun _ : ℕ => M
  let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
  let := (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let B := {p : TaggedTree E | leafAncestor p.2 (u.length + 1) = u ++ [j]}
  have hB : MeasurableSet B := measurable_snd (measurableSet_leafCylinder _ _)
  have hF₀ : Measurable F := hF.mono (N20.genFiltration_le (isCellDriving_iidTree hξ) α x.1 u.length) le_rfl
  let G (p : TaggedTree E) := B.indicator (F ∘ Prod.fst) p
  have hG : Measurable G := (hF₀.comp measurable_fst).indicator hB
  change (∫⁻ p in B, (F ∘ Prod.fst) p ∂reassembledTilt hξ α x hq hneg) = _
  rw [← lintegral_indicator hB, lintegral_reassembledTilt hξ α x hq hneg hG]
  rw [tsum_eq_single j]
  · congr 1
    let V (W : Ulam → E) := N20.birthWeight q
      (cell α x.1 (fun v => ξ (W v)) (fun v => ζ (W v)) (u ++ [j]) 0) * F W
    have hV : Measurable V := ((N20.measurable_birthWeight q).comp
      (N20.measurable_cell_eval (isCellDriving_iidTree hξ) α x.1 (u ++ [j]) 0)).mul hF₀
    calc
      _ = ∫⁻ d, ∫⁻ D, V (assembleTreeSamples d D) ∂Q ∂μ := by
        apply lintegral_congr
        intro d
        let Wt := N20.daughterBirthWeight α q x.1 (N4.driverPath hξ d, ζ d) j
        have hchild (D : ℕ → Ulam → E) :
            (∫⁻ p, G (reassembleTaggedTree j (d, D, p)) ∂T) =
            ∫⁻ p in {p | leafAncestor p.2 u.length = u},
              F (assembleTreeSamples d (fun k => if k = j then p.1 else D k)) ∂T := by
          have hA : MeasurableSet {p : TaggedTree E | leafAncestor p.2 u.length = u} :=
            measurable_snd (measurableSet_leafCylinder _ _)
          rw [← lintegral_indicator hA]
          apply lintegral_congr
          intro p
          simp [G, B, reassembleTaggedTree, Set.indicator_apply]
        have htest (D : ℕ → Ulam → E) :
            Wt * (∫⁻ p, G (reassembleTaggedTree j (d, D, p)) ∂T) =
              ∫⁻ W, V (assembleTreeSamples d (fun k => if k = j then W else D k)) ∂M := by
          rw [hchild]
          let f (W : Ulam → E) := assembleTreeSamples d (fun k => if k = j then W else D k)
          have hm := measurable_genFiltration_comp hF f
          exact lintegral_fixedMother_tilt hξ hq hneg d D j u hm
        calc
          _ = ∫⁻ D, ∫⁻ W, V (assembleTreeSamples d (fun k => if k = j then W else D k)) ∂M ∂Q :=
            lintegral_congr htest
          _ = _ := lintegral_replaceTreeSample M j
            (hV.comp (measurable_assembleTreeSamples.comp (measurable_const.prodMk measurable_id)))
      _ = _ := by
        have hm : Measurable (fun p : E × (ℕ → Ulam → E) => V (assembleTreeSamples p.1 p.2)) :=
          hV.comp measurable_assembleTreeSamples
        rw [← lintegral_prod _ hm.aemeasurable, ← lintegral_map hV measurable_assembleTreeSamples,
          map_assembleTreeSamples μ]
  · intro k hk
    have hzero (d : E) (D : ℕ → Ulam → E) (p : TaggedTree E) :
        G (reassembleTaggedTree k (d, D, p)) = 0 := by
      simp [G, B, reassembleTaggedTree, hk]
    simp only [hzero, lintegral_zero, mul_zero]

/-- Reassembly is a realization of the frozen genealogical tilted law. -/
theorem isTiltedLaw_reassembledTilt (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsTiltedLaw α x.1 (fun (W : Ulam → E) u => ξ (W u)) (fun W u => ζ (W u))
      (Measure.infinitePi fun _ : Ulam => μ) q (reassembledTilt hξ α x hq hneg) := by
  classical
  let := hξ.isProbabilityMeasure
  intro n A hA u hu
  have hn : u ≠ [] := by rintro rfl; simp at hu
  let j := u.getLast hn
  let v := u.dropLast
  have he : v ++ [j] = u := List.dropLast_append_getLast hn
  have hv : v.length = n := by
    have hh := congrArg List.length he
    change List.length (v ++ [j]) = List.length u at hh
    rw [List.length_append, List.length_singleton, hu] at hh
    exact Nat.succ.inj hh
  let F (W : Ulam → E) : ℝ≥0∞ := A.indicator 1 W
  have hF : Measurable[
      genFiltration α x.1 (fun W k => ξ (W k)) (fun W k => ζ (W k)) v.length] F := by
    rw [hv]
    exact measurable_const.indicator hA
  have h := lintegral_reassembledTilt_cylinder hξ α x hq hneg v j hF
  rw [Real.rpow_neg x.2.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos x.2 q)]
  let B := {p : TaggedTree E | leafAncestor p.2 (n + 1) = u}
  have hB : MeasurableSet B := measurable_snd (measurableSet_leafCylinder _ _)
  have hA₀ : MeasurableSet A := N20.genFiltration_le (isCellDriving_iidTree hξ) α x.1 n A hA
  have hAB : Prod.fst ⁻¹' A ∩ B = A ×ˢ {ℓ | leafAncestor ℓ (n + 1) = u} := by
    ext p
    rfl
  rw [he, hv] at h
  change (∫⁻ p in B, (Prod.fst ⁻¹' A).indicator 1 p ∂reassembledTilt hξ α x hq hneg) = _ at h
  rw [lintegral_indicator_one (measurable_fst hA₀), Measure.restrict_apply (measurable_fst hA₀), hAB] at h
  rw [h]
  congr 1
  rw [← lintegral_indicator hA₀]
  apply lintegral_congr
  intro W
  by_cases hW : W ∈ A <;> simp [F, hW, N20.birthWeight]


end GrowthFragmentationMartingales.N21
