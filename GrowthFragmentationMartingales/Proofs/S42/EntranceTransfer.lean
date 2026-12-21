/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceAssembly
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Statements.Section4
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# The jump summability of an entrance law depends only on its law

`IsEntranceLaw` fixes the finite-dimensional laws of an almost surely càdlàg path
(`fdd_eq_of_isEntranceLaw`). They determine its law on paths (`map_path_eq_of_fdd`, by the
cylinder `π`-system) and hence on the space `DLoc` of càdlàg paths (`map_dloc_eq`). There
`f ↦ ∑_{0 < s ≤ t} |Δ₋ f(s)|^q` is measurable (`measurable_jumpPowerSum_dloc`). So the almost sure
`q`-summability of the jumps holds for every realization of the entrance law as soon as it holds
for one (`ae_jumpPowerSum_ne_top_transfer`, `entranceJumpSummable_of_realization`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)

namespace GrowthFragmentationMartingales.N28

open N6

/-- The jumps of the entrance law from `0` are `q`-summable on bounded intervals for every
`q > 0` with `κ(q) ≤ 0`: the step of the proof of Lemma 4.3 that uses the compensator of the jump
sum of `Y⁺` under `Q⁺_0`. -/
def EntranceJumpSummable : Prop :=
  ∀ (c c' : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp → α < 0 → c.SpineNonLattice ωp →
    c'.IsShiftOf c ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Path), IsEntranceLaw c' α Z μ →
      ∀ (t : ℝ≥0) (q : ℝ), 0 < q → c.kappa q ≤ 0 → ∀ᵐ w ∂μ, jumpPowerSum (Z w) q t ≠ ⊤

/-- Some realization of the entrance law has `q`-summable jumps. -/
def EntranceRealizationSummable : Prop :=
  ∀ (c c' : Characteristics) (ωp α : ℝ), c.IsAdmissible ωp → α < 0 → c.SpineNonLattice ωp →
    c'.IsShiftOf c ωp →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : Ω → Path),
      IsEntranceLaw c' α Z μ ∧
        ∀ (t : ℝ≥0) (q : ℝ), 0 < q → c.kappa q ≤ 0 → ∀ᵐ w ∂μ, jumpPowerSum (Z w) q t ≠ ⊤

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

/-- An almost surely càdlàg path with measurable coordinates has a measurable version in `DLoc`. -/
theorem exists_dloc_version {Z : Ω₁ → Path} (hZm : ∀ t, Measurable fun w => Z w t)
    (hZc : ∀ᵐ w ∂μ₁, IsCadlag (Z w)) :
    ∃ Z' : Ω₁ → DLoc, Measurable Z' ∧ ∀ᵐ w ∂μ₁, (Z' w).1 = Z w := by
  classical
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hZc)
  have hcad (w : Ω₁) (hw : w ∉ N) : IsCadlag (Z w) := by
    by_contra hc
    exact hw (hNsub hc)
  have hNae : ∀ᵐ w ∂μ₁, w ∉ N := ae_iff.mpr (by simpa using hN0)
  let Z' (w : Ω₁) : DLoc := if hw : w ∈ N then ⟨fun _ => 0, IsCadlag.const⟩ else ⟨Z w, hcad w hw⟩
  have hZ'eval (w : Ω₁) (s : ℝ≥0) : (Z' w).1 s = if w ∈ N then 0 else Z w s := by
    by_cases hw : w ∈ N <;> simp [Z', hw]
  refine ⟨Z', ?_, ?_⟩
  · apply Measurable.of_comap_le
    change MeasurableSpace.comap Z' (⨆ s : ℝ≥0,
      MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s
    rw [MeasurableSpace.comap_comp]
    have hm : Measurable (fun w => (Z' w).1 s) := by
      simp_rw [hZ'eval]
      exact Measurable.ite hNm measurable_const (hZm s)
    exact hm.comap_le
  · filter_upwards [hNae] with w hw
    simp [Z', hw]

/-- The underlying path of a càdlàg path. -/
def dval (f : DLoc) : Path := f.1

theorem measurable_dval : Measurable dval := measurable_pi_iff.mpr DLoc.measurable_eval

/-- Every measurable set of càdlàg paths is cut out by a measurable set of paths. -/
theorem exists_path_set_of_measurableSet_dloc {A : Set DLoc} (hA : MeasurableSet A) :
    ∃ B : Set Path, MeasurableSet B ∧ dval ⁻¹' B = A := by
  have hle : (inferInstance : MeasurableSpace DLoc) ≤
      MeasurableSpace.comap dval (inferInstance : MeasurableSpace Path) := by
    change (⨆ s : ℝ≥0, MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤ _
    refine iSup_le fun s => ?_
    rw [show DLoc.eval s = (fun e : Path => e s) ∘ dval from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply s).comap_le
  exact hle A hA

/-- Laws on `DLoc` are determined by the laws of the underlying paths. -/
theorem map_dloc_eq {Z₁ : Ω₁ → DLoc} {Z₂ : Ω₂ → DLoc} (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂)
    (h : μ₁.map (fun w => dval (Z₁ w)) = μ₂.map (fun w => dval (Z₂ w))) :
    μ₁.map Z₁ = μ₂.map Z₂ := by
  ext A hA
  obtain ⟨B, hB, rfl⟩ := exists_path_set_of_measurableSet_dloc hA
  have hv₁ : Measurable (fun w => dval (Z₁ w)) := measurable_dval.comp hZ₁
  have hv₂ : Measurable (fun w => dval (Z₂ w)) := measurable_dval.comp hZ₂
  rw [Measure.map_apply hZ₁ hA, Measure.map_apply hZ₂ hA]
  have e₁ : μ₁ (Z₁ ⁻¹' (dval ⁻¹' B)) = μ₁.map (fun w => dval (Z₁ w)) B :=
    (Measure.map_apply hv₁ hB).symm
  have e₂ : μ₂ (Z₂ ⁻¹' (dval ⁻¹' B)) = μ₂.map (fun w => dval (Z₂ w)) B :=
    (Measure.map_apply hv₂ hB).symm
  exact e₁.trans ((congrArg (fun m : Measure Path => m B) h).trans e₂.symm)

/-- The law of a random path is determined by its finite-dimensional laws. -/
theorem map_path_eq_of_fdd [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Z₁ : Ω₁ → Path} {Z₂ : Ω₂ → Path} (h₁ : Measurable Z₁) (h₂ : Measurable Z₂)
    (hfdd : ∀ (k : ℕ) (s : Fin k → ℝ≥0),
      μ₁.map (fun w i => Z₁ w (s i)) = μ₂.map (fun w i => Z₂ w (s i))) :
    μ₁.map Z₁ = μ₂.map Z₂ := by
  have hP : IsProbabilityMeasure (μ₁.map Z₁) :=
    (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite (measurableCylinders fun _ : ℝ≥0 => ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
    let e := s.equivFin
    let τ : Fin s.card → ℝ≥0 := fun j => (e.symm j).1
    let Φ : (Fin s.card → ℝ) → (s → ℝ) := fun v i => v (e i)
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
    have hpr : Measurable (fun f : Path => fun j : Fin s.card => f (τ j)) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    have hcyl : cylinder s S = (fun f : Path => fun j => f (τ j)) ⁻¹' (Φ ⁻¹' S) := by
      ext f
      have hf : Φ (fun j => f (τ j)) = fun i : s => f i := by
        funext i
        simp [Φ, τ]
      simp only [cylinder, mem_preimage, hf]
      rfl
    have hm₁ : Measurable (fun w (j : Fin s.card) => Z₁ w (τ j)) := hpr.comp h₁
    have hm₂ : Measurable (fun w (j : Fin s.card) => Z₂ w (τ j)) := hpr.comp h₂
    have key : (μ₁.map (fun w (j : Fin s.card) => Z₁ w (τ j))) (Φ ⁻¹' S) =
        (μ₂.map (fun w (j : Fin s.card) => Z₂ w (τ j))) (Φ ⁻¹' S) := by
      rw [hfdd s.card τ]
    rw [Measure.map_apply hm₁ (hΦ hS), Measure.map_apply hm₂ (hΦ hS)] at key
    rw [hcyl, Measure.map_apply h₁ (hpr (hΦ hS)), Measure.map_apply h₂ (hpr (hΦ hS))]
    exact key
  · rw [Measure.map_apply h₁ MeasurableSet.univ, Measure.map_apply h₂ MeasurableSet.univ]
    simp

/-- Two entrance laws of the same cell process have the same finite-dimensional laws. -/
theorem fdd_eq_of_isEntranceLaw {c' : Characteristics} {α : ℝ} {Z₁ : Ω₁ → Path}
    {Z₂ : Ω₂ → Path} (h₁ : IsEntranceLaw c' α Z₁ μ₁) (h₂ : IsEntranceLaw c' α Z₂ μ₂)
    (k : ℕ) (s : Fin k → ℝ≥0) :
    μ₁.map (fun w i => Z₁ w (s i)) = μ₂.map (fun w i => Z₂ w (s i)) := by
  have := h₁.1
  have := h₂.1
  obtain ⟨Ω', mΩ', ν, η, ζ', hη⟩ := exists_driver c'
  let _ := mΩ'
  have hm₁ : Measurable (fun w (i : Fin k) => Z₁ w (s i)) :=
    measurable_pi_iff.mpr fun i => h₁.2.1 (s i)
  have hm₂ : Measurable (fun w (i : Fin k) => Z₂ w (s i)) :=
    measurable_pi_iff.mpr fun i => h₂.2.1 (s i)
  have : IsProbabilityMeasure (μ₁.map (fun w (i : Fin k) => Z₁ w (s i))) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ₂.map (fun w (i : Fin k) => Z₂ w (s i))) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hm₁.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hm₂.aemeasurable g.continuous.aestronglyMeasurable]
  have hb : ∃ C, ∀ z, |g z| ≤ C :=
    ⟨‖g‖, fun z => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z⟩
  exact tendsto_nhds_unique (h₁.2.2.2 Ω' ν η ζ' hη k s g g.continuous hb)
    (h₂.2.2.2 Ω' ν η ζ' hη k s g g.continuous hb)

/-- The jump power sum of a càdlàg path is measurable in the path. -/
theorem measurable_jumpPowerSum_dloc (q : ℝ) (t : ℝ≥0∞) :
    Measurable (fun f : DLoc => jumpPowerSum f.1 q t) := by
  classical
  let b (f : DLoc) (n : ℕ) := (localJumpTimeCover n f).untopD 0
  have hb (n : ℕ) : Measurable (fun f => b f n) := (localJumpTimeCover_spec.1 n).untopD 0
  have hm (n : ℕ) : Measurable (fun f => negJump f.1 (b f n)) := by
    let v (f : DLoc) := f.1 (b f n)
    let w (f : DLoc) := Function.leftLim f.1 (b f n)
    have hv : Measurable v := DLoc.measurable_eval₂.comp (measurable_id.prodMk (hb n))
    have hw : Measurable w :=
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2).comp
        (measurable_id.prodMk (hb n))
    exact (hw.sub hv).ite
      ((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv hw)) measurable_const
  have hcover (f : DLoc) (s : ℝ≥0) (hs : 0 < negJump f.1 s) : ∃ n, b f n = s := by
    have hs0 : 0 < s := by
      apply pos_of_ne_zero
      rintro rfl
      simp at hs
    have hd : f.1 s ≠ Function.leftLim f.1 s := by
      intro he
      simp [negJump, he] at hs
    obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 f s hs0 hd
    exact ⟨n, by simp only [b, hn, WithTop.untopD_coe]⟩
  let g (f : DLoc) (s : ℝ≥0) : ℝ≥0∞ :=
    if 0 < s ∧ (s : ℝ≥0∞) ≤ t ∧ 0 < negJump f.1 s then ENNReal.ofReal (negJump f.1 s ^ q)
    else 0
  let first (f : DLoc) (n : ℕ) : Prop := ∀ k : Fin n, b f k ≠ b f n
  have he (f : DLoc) : jumpPowerSum f.1 q t =
      ∑' n, if first f n then g f (b f n) else 0 := by
    let A := {n : ℕ | first f n}
    let i (n : A) : ℝ≥0 := b f n
    have hi : Function.Injective i := by
      intro m n hmn
      apply Subtype.ext
      rcases lt_trichotomy m.1 n.1 with h | h | h
      · exact (n.2 ⟨m.1, h⟩ hmn).elim
      · exact h
      · exact (m.2 ⟨n.1, h⟩ hmn.symm).elim
    have hsupp : Function.support (g f) ⊆ range i := by
      intro s hs
      have hp : 0 < negJump f.1 s := by
        by_contra hn
        apply hs
        simp [g, hn]
      let n := Nat.find (hcover f s hp)
      have hn : b f n = s := Nat.find_spec (hcover f s hp)
      exact ⟨⟨n, fun k hk => Nat.find_min (hcover f s hp) k.2 (hk.trans hn)⟩, hn⟩
    calc
      jumpPowerSum f.1 q t = ∑' s, g f s := rfl
      _ = ∑' n : A, g f (i n) := (hi.tsum_eq hsupp).symm
      _ = _ := by
        rw [tsum_subtype A (fun n => g f (b f n))]
        apply tsum_congr
        intro n
        by_cases hn : first f n
        · simp [A, hn]
        · simp [A, hn]
  simp_rw [he]
  refine Measurable.tsum fun n => ?_
  have hfirst : MeasurableSet {f : DLoc | first f n} := by
    rw [show {f : DLoc | first f n} = ⋂ k : Fin n, {f | b f k = b f n}ᶜ by
      ext f
      simp [first]]
    exact MeasurableSet.iInter fun k => (measurableSet_eq_fun (hb k) (hb n)).compl
  have hg : Measurable (fun f => g f (b f n)) := by
    refine ((hm n).pow_const q).ennreal_ofReal.ite ?_ measurable_const
    exact (measurableSet_lt measurable_const (hb n)).inter
      ((measurableSet_le (measurable_coe_nnreal_ennreal.comp (hb n)) measurable_const).inter
        (measurableSet_lt measurable_const (hm n)))
  exact hg.ite hfirst measurable_const

/-- The almost sure `q`-summability of the jumps transfers between realizations of the entrance
law. -/
theorem ae_jumpPowerSum_ne_top_transfer {c' : Characteristics} {α : ℝ} {Z₁ : Ω₁ → Path}
    {Z₂ : Ω₂ → Path} (h₁ : IsEntranceLaw c' α Z₁ μ₁) (h₂ : IsEntranceLaw c' α Z₂ μ₂)
    (q : ℝ) (t : ℝ≥0∞) (hJ : ∀ᵐ w ∂μ₁, jumpPowerSum (Z₁ w) q t ≠ ⊤) :
    ∀ᵐ w ∂μ₂, jumpPowerSum (Z₂ w) q t ≠ ⊤ := by
  have := h₁.1
  have := h₂.1
  obtain ⟨Z₁', hm₁, hae₁⟩ := exists_dloc_version h₁.2.1 h₁.2.2.1
  obtain ⟨Z₂', hm₂, hae₂⟩ := exists_dloc_version h₂.2.1 h₂.2.2.1
  have hZ₁ : Measurable Z₁ := measurable_pi_iff.mpr h₁.2.1
  have hZ₂ : Measurable Z₂ := measurable_pi_iff.mpr h₂.2.1
  have hpath : μ₁.map (fun w => dval (Z₁' w)) = μ₂.map (fun w => dval (Z₂' w)) := by
    have hae₁' : (fun w => dval (Z₁' w)) =ᵐ[μ₁] Z₁ := hae₁
    have hae₂' : (fun w => dval (Z₂' w)) =ᵐ[μ₂] Z₂ := hae₂
    rw [Measure.map_congr hae₁', Measure.map_congr hae₂']
    exact map_path_eq_of_fdd hZ₁ hZ₂ (fdd_eq_of_isEntranceLaw h₁ h₂)
  have hlaw := map_dloc_eq hm₁ hm₂ hpath
  let E := {f : DLoc | jumpPowerSum f.1 q t = ⊤}
  have hE : MeasurableSet E := measurable_jumpPowerSum_dloc q t (measurableSet_singleton ⊤)
  have h0 : μ₁ (Z₁' ⁻¹' E) = 0 := by
    have hn : ∀ᵐ w ∂μ₁, Z₁' w ∉ E := by
      filter_upwards [hJ, hae₁] with w hw he
      change ¬ jumpPowerSum (Z₁' w).1 q t = ⊤
      rw [he]
      exact hw
    have h' := ae_iff.mp hn
    simp only [not_not] at h'
    exact h'
  have h0' : μ₂ (Z₂' ⁻¹' E) = 0 := by
    rw [← Measure.map_apply hm₂ hE, ← hlaw, Measure.map_apply hm₁ hE, h0]
  have hae : ∀ᵐ w ∂μ₂, Z₂' w ∉ E := by
    apply ae_iff.mpr
    simp only [not_not]
    exact h0'
  filter_upwards [hae, hae₂] with w hw he
  rw [← he]
  exact hw

/-- The summability of the jumps for every realization of the entrance law follows from it for
one realization. -/
theorem entranceJumpSummable_of_realization (h : EntranceRealizationSummable) :
    EntranceJumpSummable := by
  intro c c' ωp α hc hα hlat hs Ω _ μ Z hE t q hq hk
  obtain ⟨Ω₀, m₀, μ₀, Z₀, hE₀, hJ₀⟩ := h c c' ωp α hc hα hlat hs
  let _ := m₀
  exact ae_jumpPowerSum_ne_top_transfer hE₀ hE q t (hJ₀ t q hq hk)

end GrowthFragmentationMartingales.N28
