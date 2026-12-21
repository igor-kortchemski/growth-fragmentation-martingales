/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.RestartedSideFamilies
public import GrowthFragmentationMartingales.Proofs.S42.TaggedCadlag
public import GrowthFragmentationMartingales.Proofs.S42.JointSideLaw

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N6 N21

theorem measurable_liveAtom : Measurable liveAtom := by
  unfold liveAtom
  exact Measure.measurable_dirac.ite (measurableSet_lt measurable_const measurable_id) measurable_const

theorem measurable_sum_measure {A I : Type*} [MeasurableSpace A] [Countable I]
    {F : I → A → Measure ℝ} (h : ∀ i, Measurable (F i)) :
    Measurable (fun a => Measure.sum (fun i => F i a)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [Measure.sum_apply _ hS]
  exact Measurable.tsum fun i => (Measure.measurable_coe hS).comp (h i)

theorem measurable_taggedSidePopulation {A : Type*} [MeasurableSpace A]
    {G : A → ℝ≥0 → ℝ × ℕ} (hG : Measurable G) {B : A → (ℕ × ℕ) → ℝ≥0∞}
    (hB : ∀ l, Measurable (fun a => B a l)) {K : A → (ℕ × ℕ) → ℝ≥0 → Measure ℝ}
    (hK : ∀ l, Measurable (fun p : A × ℝ≥0 => K p.1 l p.2)) (t : ℝ≥0) :
    Measurable (fun a => taggedSidePopulation (G a) (B a) (K a) t) := by
  unfold taggedSidePopulation
  exact (measurable_liveAtom.comp ((measurable_pi_apply t).comp hG).fst).add
    (measurable_sum_measure fun l =>
      ((hK l).comp (measurable_id.prodMk (measurable_const.sub (hB l).ennreal_toNNReal))).ite
        (measurableSet_le (hB l) measurable_const) measurable_const)

theorem measurable_eveSidePopulation {A : Type*} [MeasurableSpace A]
    {e : A → DLoc} (he : Measurable e) {K : A → ℕ → ℝ → ℝ≥0 → Measure ℝ}
    (hK : ∀ j, Measurable (fun p : A × ℝ × ℝ≥0 => K p.1 j p.2.1 p.2.2)) (t : ℝ≥0) :
    Measurable (fun a => eveSidePopulation (e a).1 (K a) t) := by
  unfold eveSidePopulation
  refine (measurable_liveAtom.comp ((DLoc.measurable_eval t).comp he)).add
    (measurable_sum_measure fun j => ?_)
  have hj := (measurable_eveRank_dloc j).1.comp he
  have hz := (measurable_eveRank_dloc j).2.comp he
  exact ((hK j).comp (measurable_id.prodMk (hz.prodMk
    (measurable_const.sub hj.ennreal_toNNReal)))).ite (measurableSet_le hj measurable_const) measurable_const

/-- Evaluation after rounding the requested age to a countable grid is
measurable in the path and the age. -/
theorem measurable_sideGridObservation (grid : ℕ → ℝ≥0) {step : ℝ≥0 → ℕ}
    (hstep : Measurable step) :
    Measurable (fun p : (ℝ≥0 → Measure ℝ) × ℝ≥0 => p.1 (grid (step p.2))) := by
  let eval (p : (ℝ≥0 → Measure ℝ) × ℕ) := p.1 (grid p.2)
  have heval : Measurable eval := measurable_from_prod_countable_left fun k => measurable_pi_apply (grid k)
  exact heval.comp (measurable_fst.prodMk (hstep.comp measurable_snd))

set_option maxHeartbeats 1000000 in
/-- Recover all label times by a measurable observable of the two tagged coordinates. -/
theorem exists_taggedLabelTime_observation :
    ∃ B : (ℝ≥0 → ℝ × ℕ) → (ℕ × ℕ) → ℝ≥0∞, Measurable B ∧
      ∀ (f : DLoc) (g : ℝ≥0 → ℝ × ℕ), f.1 = (fun t => (g t).1) →
        ∀ l, B g l = taggedIntervalRank f g l.1 l.2 := by
  let G := ℝ≥0 → ℝ × ℕ
  let project : DLoc × G → Path × G := Prod.map dval id
  have hm : (inferInstance : MeasurableSpace (DLoc × G)) ≤
      (inferInstance : MeasurableSpace (Path × G)).comap project := by
    change (inferInstance : MeasurableSpace DLoc).prod (inferInstance : MeasurableSpace G) ≤
      ((inferInstance : MeasurableSpace Path).prod (inferInstance : MeasurableSpace G)).comap project
    rw [show project = Prod.map dval id from rfl, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_id]
    exact sup_le_sup_right (MeasurableSpace.comap_mono (dloc_le_comap :
      (inferInstance : MeasurableSpace DLoc) ≤ MeasurableSpace.comap dval inferInstance)) _
  have hex (l : ℕ × ℕ) :
      ∃ B : Path × G → ℝ≥0∞, Measurable B ∧
        (fun p : DLoc × G => taggedIntervalRank p.1 p.2 l.1 l.2) = B ∘ project := by
    have H := (measurable_taggedIntervalRank l.1 l.2).mono hm le_rfl
    exact H.exists_eq_measurable_comp
  choose B hB hcomp using hex
  let embed (g : G) : Path × G := (fun t => (g t).1, g)
  have hembed : Measurable embed :=
    (Measurable.of_eval fun t => (measurable_pi_apply t).fst).prodMk measurable_id
  refine ⟨fun g l => B l (embed g), Measurable.of_eval (fun l => (hB l).comp hembed), ?_⟩
  intro f g hf l
  have H : B l (f.1, g) = taggedIntervalRank f g l.1 l.2 := (congrFun (hcomp l) (f, g)).symm
  change B l ((fun t => (g t).1), g) = _
  rwa [← hf]

/-- A measurable injective selection preserves the fresh family law jointly with the path. -/
theorem map_side_reindex {P I J A : Type*} [MeasurableSpace P] [MeasurableSpace A]
    {ν : Measure P} [IsFiniteMeasure ν] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : P → I → J} (hf : ∀ᵐ p ∂ν, Function.Injective (f p))
    (hF : Measurable (fun p : P × (J → A) => (p.1, p.2 ∘ f p.1))) :
    (ν.prod (Measure.infinitePi fun _ : J => μ)).map
      (fun p => (p.1, p.2 ∘ f p.1)) = ν.prod (Measure.infinitePi fun _ : I => μ) := by
  ext S hS
  rw [Measure.map_apply hF hS, ← lintegral_indicator_one (hF hS), ← lintegral_indicator_one hS]
  exact lintegral_side_reindex hf (measurable_const.indicator hS) hF

/-- At fixed mass the side families at the tilted labels can be evaluated
with the same measurable observation as the ordinary families at Eve ranks. -/
theorem map_tilted_sideObservation_eq_eveSide {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x ω : ℝ} (hx : 0 < x) (hc : c.IsAdmissible ω) (h : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ ω P)
    {F : Ω × (ℕ → ℕ) → DLoc} (hF : Measurable F)
    (hFe : ∀ᵐ p ∂P, (F p).1 = fun t => (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1)
    (hlife : ∀ᵐ p ∂P, leafBirthTime α x (ξ p.1) (ζ p.1) p.2 = ⊤)
    (hpow : ∀ᵐ p ∂P, ∀ u, jumpPowerSum (cell α x (ξ p.1) (ζ p.1) u) ω ⊤ ≠ ⊤)
    (hdec : ∀ᵐ p ∂P, Tendsto (discountedJump (F p).1) atTop (𝓝 0))
    {Obs : (ℝ≥0 → Measure ℝ) × ℝ≥0 → Measure ℝ} (hObs : Measurable Obs) :
    P.map (fun p t => taggedSidePopulation (taggedPath α x (ξ p.1) (ζ p.1) p.2)
      (fun l => labelBirthTime α x (ξ p.1) (ζ p.1) p.2 l.1 l.2)
      (fun l a => Obs (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2, a)) t) =
      ((P.map F).prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun p t => eveSidePopulation p.1.1 (fun j z a => Obs (pop α z (ξ (p.2 j)) (ζ (p.2 j)), a)) t) := by
  classical
  let A := Ω × (ℕ → ℕ)
  let L := ℕ × ℕ
  let I := L ⊕ ℕ
  let T (p : A) := taggedPath α x (ξ p.1) (ζ p.1) p.2
  let Z (p : A) (l : L) := labelJumpSize α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
  let B (p : A) (l : L) := labelBirthTime α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
  let W (p : A) (l : L) := sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2
  let K (z : ℝ) (w : Ω) := pop α z (ξ w) (ζ w)
  let Q : Measure (L → Ω) := Measure.infinitePi fun _ => μ
  let R : Measure (I → Ω) := Measure.infinitePi fun _ => μ
  let S : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  let hroot : c.IsRoot ω := ⟨hc.2.1.le, hc.2.2.2.1⟩
  let _ := isProbabilityMeasure_of_isTiltedLaw h hx hroot hc.1 hP
  let _ := (h.isDriver []).isProbabilityMeasure
  obtain ⟨C, hC, hCe⟩ := exists_taggedLabelTime_observation
  let G (p : (ℝ≥0 → ℝ × ℕ) × (L → ℝ≥0 → Measure ℝ)) :=
    fun t => taggedSidePopulation p.1 (C p.1) (fun l a => Obs (p.2 l, a)) t
  have hG : Measurable G := Measurable.of_eval fun t =>
    measurable_taggedSidePopulation measurable_fst
      (fun l => (measurable_pi_apply l).comp (hC.comp measurable_fst))
      (fun l => hObs.comp (((measurable_pi_apply l).comp measurable_fst.snd).prodMk measurable_snd)) t
  have hfin := ae_leafAncestor_birthTime_ne_top h hP
  have htime : ∀ᵐ p ∂P, C (T p) = B p := by
    filter_upwards [hFe, hfin, hpow] with p hp hpf hpu
    funext l
    exact (hCe _ _ hp l).trans (taggedIntervalRank_readback
      (fun u => (h.isDriver u).cadlag _) (fun u => (h.isDriver u).zero _)
      hc.2.1.le hpf (hpu _) (F p) hp).1
  have hleft : (fun p : A => fun t =>
      taggedSidePopulation (T p) (B p) (fun l a => Obs (W p l, a)) t) =ᵐ[P]
      fun p => G (T p, W p) := by
    filter_upwards [htime] with p hp
    funext t
    rw [← hp]
  have hjoint := map_taggedSide_eq_fresh hx hroot hc.1 h hP
  obtain ⟨D, hD, hDe⟩ := exists_taggedSide_observation α
  let O (p : A) := D (observe α x ξ ζ p)
  have hO : Measurable O := hD.comp (measurable_observe h α x)
  have hOe : ∀ᵐ p ∂P, O p = (T p, fun l => (W p l, Z p l)) := by
    filter_upwards [hfin] with p hp
    exact hDe _ _ _ _ (fun u => (h.isDriver u).cadlag _) hp
  have hW : AEMeasurable (fun p : A => (T p, W p)) P :=
    (hO.fst.prodMk (Measurable.of_eval fun l => ((measurable_pi_apply l).comp hO.snd).fst)).aemeasurable.congr
      (hOe.mono fun p hp => by simp [hp])
  have hK : Measurable (fun p : ℝ × Ω => K p.1 p.2) :=
    (measurable_arrayPop α).comp (measurable_fst.prodMk ((measurable_drivingArray h).comp measurable_snd))
  have hZ (l : L) : AEMeasurable (fun p : A => Z p l) P :=
    ((measurable_pi_apply l).comp hO.snd).snd.aemeasurable.congr (hOe.mono fun p hp => by simp [hp])
  have hR : AEMeasurable (fun p : A × (L → Ω) => (T p.1, fun l => K (Z p.1 l) (p.2 l))) (P.prod Q) :=
    ((measurable_taggedPath h).comp measurable_fst).aemeasurable.prodMk (AEMeasurable.of_eval fun l =>
      hK.comp_aemeasurable ((hZ l).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst |>.prodMk
        (((measurable_pi_apply l).comp measurable_snd).aemeasurable)))
  have ht := Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q) |>.ae htime
  rw [Measure.map_congr hleft]
  change P.map (G ∘ fun p => (T p, W p)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hW, hjoint,
    AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hR]
  have h₁ : (fun p : A × (L → Ω) => G (T p.1, fun l => K (Z p.1 l) (p.2 l))) =ᵐ[P.prod Q]
      fun p t => taggedSidePopulation (T p.1) (B p.1) (fun l a => Obs (K (Z p.1 l) (p.2 l), a)) t := by
    filter_upwards [ht] with p hp
    simp [G, hp]
  change (P.prod Q).map (fun p => G (T p.1, fun l => K (Z p.1 l) (p.2 l))) = _
  rw [Measure.map_congr h₁]
  let V (p : A × (I → Ω)) := (p.1, p.2 ∘ (Sum.inl : L → I))
  have hV : MeasurePreserving V (P.prod R) (P.prod Q) :=
    (MeasurePreserving.id P).prod (measurePreserving_side_reindex Sum.inl_injective)
  let H (p : A × (L → Ω)) := fun t => taggedSidePopulation (T p.1) (B p.1)
    (fun l a => Obs (K (Z p.1 l) (p.2 l), a)) t
  have hH : AEMeasurable H (P.prod Q) := (hG.comp_aemeasurable hR).congr h₁
  have hHm : AEMeasurable H ((P.prod R).map V) := hV.map_eq.symm ▸ hH
  change (P.prod Q).map H = _
  rw [← hV.map_eq, AEMeasurable.map_map_of_aemeasurable hHm hV.measurable.aemeasurable]
  let enum (n : ℕ) : L := (Encodable.decode₂ L n).getD (0, 0)
  have henum : Function.Surjective enum := fun l => ⟨Encodable.encode l, by
    unfold enum; rw [Encodable.encodek₂]; rfl⟩
  let J (p : A) := taggedEveSideIndex enum (F p) (T p) (F p) 0
  have hJ (j : ℕ) : Measurable (fun p : A => J p j) :=
    measurable_taggedEveSideIndex enum hF (measurable_taggedPath h) hF measurable_const j
  let Y (p : A × (ℕ → Ω)) := fun t => eveSidePopulation (F p.1).1 (fun j z a => Obs (K z (p.2 j), a)) t
  have hY : Measurable Y := Measurable.of_eval fun t => measurable_eveSidePopulation
    (hF.comp measurable_fst) (fun j => hObs.comp
      ((hK.comp (measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_fst.snd))).prodMk
        measurable_snd.snd)) t
  let E (p : A × (I → Ω)) := (p.1, p.2 ∘ J p.1)
  let : MeasurableSingletonClass I := ⟨fun i => by
    cases i with
    | inl l => simpa only [image_singleton] using (measurableSet_singleton l).inl_image (β := ℕ)
    | inr j => simpa only [image_singleton] using (measurableSet_singleton j).inr_image (α := L)⟩
  have hEval : Measurable (fun p : (I → Ω) × I => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hEm : Measurable E := measurable_fst.prodMk (Measurable.of_eval fun j =>
    hEval.comp (measurable_snd.prodMk ((hJ j).comp measurable_fst)))
  have hE := map_side_reindex (ν := P) (μ := μ)
    (ae_of_all _ fun p => taggedEveSideIndex_injective enum (F p) (T p) (F p) 0) hEm
  have h₂ : H ∘ V =ᵐ[P.prod R] Y ∘ E := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hFe, Measure.quasiMeasurePreserving_fst.ae hfin,
      Measure.quasiMeasurePreserving_fst.ae hlife, Measure.quasiMeasurePreserving_fst.ae hpow,
      Measure.quasiMeasurePreserving_fst.ae hdec] with p h₁ h₂ h₃ h₄ h₅
    funext t
    exact taggedSidePopulation_eq_eveSidePopulation (fun u => (h.isDriver u).cadlag _)
      (fun u => (h.isDriver u).zero _) hc.2.1.le h₂ h₃ (fun _ => h₄ _) h₁ h₅ henum
      (fun i z a => Obs (K z (p.2 i), a)) t
  rw [Measure.map_congr h₂, ← Measure.map_map hY hEm, hE]
  let D (p : DLoc × (ℕ → Ω)) := fun t =>
    eveSidePopulation p.1.1 (fun j z a => Obs (K z (p.2 j), a)) t
  have hD' : Measurable D := Measurable.of_eval fun t => measurable_eveSidePopulation measurable_fst
    (fun j => hObs.comp
      ((hK.comp (measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_fst.snd))).prodMk
        measurable_snd.snd)) t
  have hmap := (MeasurePreserving.prod
    (show MeasurePreserving F P (P.map F) from ⟨hF, rfl⟩) (MeasurePreserving.id S)).map_eq
  change (P.prod S).map (D ∘ Prod.map F id) = _
  rw [← Measure.map_map hD' (hF.prodMap measurable_id), hmap]

end GrowthFragmentationMartingales.N28
