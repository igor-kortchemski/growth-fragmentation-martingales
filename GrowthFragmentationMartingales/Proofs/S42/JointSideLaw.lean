/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.PathSideProduct
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import GrowthFragmentationMartingales.Proofs.T42.ParametricSideObservation
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N21

private theorem eq_of_joint_product_tests {T I Q : Type*} [MeasurableSpace T] [MeasurableSpace Q]
    {M M' : Measure (T × (I → Q))} [IsProbabilityMeasure M] [IsProbabilityMeasure M']
    (h : ∀ (S : Finset I) (G : T → ℝ≥0∞) (H : I → Q → ℝ≥0∞),
      Measurable G → (∀ i, Measurable (H i)) →
      (∫⁻ p, G p.1 * (∏ i ∈ S, H i (p.2 i)) ∂M) =
        ∫⁻ p, G p.1 * (∏ i ∈ S, H i (p.2 i)) ∂M') : M = M' := by
  classical
  let C : Set (Set T) := {s | MeasurableSet s}
  let D : Set (Set (I → Q)) := squareCylinders (fun _ : I => {s : Set Q | MeasurableSet s})
  have hD₁ : generateFrom D = (MeasurableSpace.pi : MeasurableSpace (I → Q)) := generateFrom_squareCylinders
  have hD₂ : IsPiSystem D := isPiSystem_squareCylinders
    (fun _ => isPiSystem_measurableSet) (fun _ => MeasurableSet.univ)
  have hD₃ : IsCountablySpanning D := by
    refine ⟨fun _ => univ, fun _ => ?_, iUnion_const _⟩
    exact ⟨∅, fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩
  apply ext_of_generate_finite (image2 (· ×ˢ ·) C D)
    (generateFrom_eq_prod generateFrom_measurableSet hD₁ isCountablySpanning_measurableSet hD₃).symm
    (isPiSystem_measurableSet.prod hD₂) _ (by simp)
  rintro _ ⟨A, hA, _, ⟨S, B, hB, rfl⟩, rfl⟩
  let G : T → ℝ≥0∞ := A.indicator 1
  let H (i : I) : Q → ℝ≥0∞ := (B i).indicator 1
  have hA' : MeasurableSet A := hA
  have hB' (i : I) : MeasurableSet (B i) := hB i (mem_univ _)
  have hm : MeasurableSet (A ×ˢ (S : Set I).pi B) :=
    hA'.prod (MeasurableSet.pi S.countable_toSet fun i _ => hB' i)
  have he (p : T × (I → Q)) :
      G p.1 * (∏ i ∈ S, H i (p.2 i)) = (A ×ˢ (S : Set I).pi B).indicator (1 : T × (I → Q) → ℝ≥0∞) p := by
    simp only [G, H, indicator_apply, Pi.one_apply, Finset.prod_boole, mem_prod, mem_pi,
      Finset.mem_coe]
    split_ifs <;> simp_all
  have hh := h S G H (measurable_const.indicator hA')
    (fun i => measurable_const.indicator (hB' i))
  simpa only [he, lintegral_indicator_one hm] using hh

/-- Under the tilted law the joint side-family law can be realized using a fresh
independent driver array at each label and its actual relinquished mass. -/
theorem map_taggedSide_eq_fresh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ q P) :
    let T (p : Ω × (ℕ → ℕ)) := taggedPath α x (ξ p.1) (ζ p.1) p.2
    let B (p : Ω × (ℕ → ℕ)) (l : ℕ × ℕ) := sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
    let z (p : Ω × (ℕ → ℕ)) (l : ℕ × ℕ) := labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
    P.map (fun p => (T p, B p)) =
      (P.prod (Measure.infinitePi (fun _ : ℕ × ℕ => μ))).map
        (fun p => (T p.1, fun l => pop α (z p.1 l) (ξ (p.2 l)) (ζ (p.2 l)))) := by
  dsimp only
  let _ := (h.isDriver []).isProbabilityMeasure
  let _ := isProbabilityMeasure_of_isTiltedLaw h hx hq hneg hP
  let P₀ := Measure.infinitePi (fun _ : ℕ × ℕ => μ)
  let A := Ω × (ℕ → ℕ)
  let T (p : A) := taggedPath α x (ξ p.1) (ζ p.1) p.2
  let B (p : A) (l : ℕ × ℕ) := sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
  let z (p : A) (l : ℕ × ℕ) := labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
  obtain ⟨D, hD, hDe⟩ := exists_taggedSide_observation α
  let F (p : A) := D (cell α x (ξ p.1) (ζ p.1), p.2)
  have hmF : Measurable F := hD.comp (((measurable_cellArray_param h α).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have he : ∀ᵐ p ∂P, F p = (T p, fun l => (B p l, z p l)) := by
    filter_upwards [ae_leafAncestor_birthTime_ne_top h hP] with p hp
    exact hDe x _ _ _ (fun u => (h.isDriver u).cadlag _) hp
  let T' (p : A) := (F p).1
  let B' (p : A) (l : ℕ × ℕ) := (F p).2 l |>.1
  let z' (p : A) (l : ℕ × ℕ) := (F p).2 l |>.2
  let K (a : ℝ) (w : Ω) := pop α a (ξ w) (ζ w)
  have hK : Measurable (fun p : ℝ × Ω => K p.1 p.2) :=
    (measurable_arrayPop α).comp (measurable_fst.prodMk ((measurable_drivingArray h).comp measurable_snd))
  let L (p : A) := (T' p, B' p)
  let R (p : A × ((ℕ × ℕ) → Ω)) := (T' p.1, fun l => K (z' p.1 l) (p.2 l))
  have hmL : Measurable L := hmF.fst.prodMk (measurable_pi_iff.mpr fun l =>
    ((measurable_pi_apply l).comp hmF.snd).fst)
  have hmR : Measurable R := (hmF.fst.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun l => hK.comp
      ((((measurable_pi_apply l).comp hmF.snd).snd.comp measurable_fst).prodMk
        ((measurable_pi_apply l).comp measurable_snd)))
  change P.map (fun p => (T p, B p)) =
    (P.prod P₀).map (fun p => (T p.1, fun l => K (z p.1 l) (p.2 l)))
  have heL : (fun p => (T p, B p)) =ᵐ[P] L := he.mono fun p hp => by
    simp [L, T', B', hp]
  have heR : (fun p : A × ((ℕ × ℕ) → Ω) => (T p.1, fun l => K (z p.1 l) (p.2 l))) =ᵐ[P.prod P₀] R :=
    (Measure.quasiMeasurePreserving_fst.ae he).mono fun p hp => by
      simp [R, T', z', hp]
  rw [Measure.map_congr heL, Measure.map_congr heR]
  let _ : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hmL.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((P.prod P₀).map R) :=
    (Measure.isProbabilityMeasure_map_iff hmR.aemeasurable).mpr inferInstance
  apply eq_of_joint_product_tests
  intro S G H hG hH
  let Φ (p : (ℝ≥0 → ℝ × ℕ) × ((ℕ × ℕ) → (ℝ≥0 → Measure ℝ))) :=
    G p.1 * ∏ l ∈ S, H l (p.2 l)
  have hΦ : Measurable Φ := (hG.comp measurable_fst).mul
    (Finset.measurable_fun_prod _ fun l _ => (hH l).comp ((measurable_pi_apply l).comp measurable_snd))
  change (∫⁻ p, Φ p ∂P.map L) = ∫⁻ p, Φ p ∂(P.prod P₀).map R
  rw [lintegral_map hΦ hmL, lintegral_map hΦ hmR]
  rw [lintegral_prod (fun p => Φ (R p)) (hΦ.comp hmR).aemeasurable]
  have hprod (p : A) :
      (∫⁻ w, Φ (R (p, w)) ∂P₀) =
        G (T' p) * ∏ l ∈ S, ∫⁻ w, H l (K (z' p l) w) ∂μ := by
    let J (l : ℕ × ℕ) (w : Ω) := H l (K (z' p l) w)
    have hJ (l : ℕ × ℕ) : Measurable (J l) := (hH l).comp (hK.comp measurable_prodMk_left)
    let V (l : ℕ × ℕ) := J l ∘ (fun w : (ℕ × ℕ) → Ω => w l)
    have hV (l : ℕ × ℕ) : Measurable (V l) := (hJ l).comp (measurable_pi_apply l)
    change (∫⁻ w, G (T' p) * ∏ l ∈ S, V l w ∂P₀) = _
    rw [lintegral_const_mul _ (Finset.measurable_fun_prod S fun l _ => hV l),
      lintegral_prod_eq_prod_lintegral_of_indepFun S V (iIndepFun_infinitePi hJ) hV]
    congr 1
    apply Finset.prod_congr rfl
    intro l _
    calc
      (∫⁻ w, V l w ∂P₀) = ∫⁻ w, J l w ∂P₀.map (fun W => W l) :=
        (lintegral_map (hJ l) (measurable_pi_apply l)).symm
      _ = _ := by rw [show P₀.map (fun W => W l) = μ from Measure.infinitePi_map_eval _ l]
  simp_rw [hprod]
  have hs := sideProduct_of_isTiltedLaw hx hq hneg h hP S G hG H hH
  refine (lintegral_congr_ae (he.mono fun p hp => by simp [Φ, L, T', B', hp, T, B])).trans
    (hs.trans (lintegral_congr_ae (he.mono fun p hp => by simp [T', z', K, hp, T, z])))

/-- Relabeling an independent array by an injection preserves the
independent law on the selected coordinates. -/
theorem measurePreserving_side_reindex {I J A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {f : I → J} (hf : Function.Injective f) :
    MeasurePreserving (fun w : J → A => w ∘ f)
      (Measure.infinitePi fun _ : J => μ) (Measure.infinitePi fun _ : I => μ) := by
  let Q : Measure (J → A) := Measure.infinitePi fun _ : J => μ
  have hm (i : I) : Measurable (fun w : J → A => w (f i)) := measurable_pi_apply (f i)
  refine ⟨Measurable.of_eval hm, ?_⟩
  have hind : iIndepFun (fun j (w : J → A) => w j) Q :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have he := (hind.precomp hf).map_fun_eq_infinitePi_map hm
  change Q.map (fun (w : J → A) i => w (f i)) = _
  rw [he]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval _ (f i)

/-- The relabeling may depend on the independent path. For each realized
path the selection need only be injective. -/
theorem lintegral_side_reindex {P I J A : Type*} [MeasurableSpace P] [MeasurableSpace A]
    {ν : Measure P} [IsFiniteMeasure ν] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : P → I → J} (hf : ∀ᵐ p ∂ν, Function.Injective (f p))
    {G : P × (I → A) → ℝ≥0∞} (hG : Measurable G)
    (hF : Measurable (fun p : P × (J → A) => (p.1, p.2 ∘ f p.1))) :
    (∫⁻ p, G (p.1, p.2 ∘ f p.1) ∂ν.prod (Measure.infinitePi fun _ : J => μ)) =
      ∫⁻ p, G p ∂ν.prod (Measure.infinitePi fun _ : I => μ) := by
  let F (p : P × (J → A)) := (p.1, p.2 ∘ f p.1)
  have hGF : Measurable (fun p => G (F p)) := hG.comp hF
  rw [lintegral_prod _ hGF.aemeasurable, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr_ae (hf.mono fun p hp => ?_)
  let H (w : I → A) := G (p, w)
  have hH : Measurable H := hG.comp measurable_prodMk_left
  have h := measurePreserving_side_reindex (μ := μ) hp
  change (∫⁻ w, H (w ∘ f p) ∂(Measure.infinitePi fun _ : J => μ)) = _
  rw [← lintegral_map hH h.measurable, h.map_eq]

end GrowthFragmentationMartingales.N28
