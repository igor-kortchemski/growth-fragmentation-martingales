/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.TaggedCadlag
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRegularity
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRestartLaw
public import GrowthFragmentationMartingales.Proofs.S42.EveDiscount
public import GrowthFragmentationMartingales.Proofs.S42.RestartedSideLaw

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N17 N21

/-- The noncentered path after a finite deterministic shift. -/
noncomputable def eveAfter (a : ℝ≥0) (f : DLoc) : DLoc :=
  ⟨fun t => f.1 (a + t), by
    have H := (DLoc.shift a f).2.continuous_comp (g := fun z : ℝ => z + f.1 a)
      (continuous_add_const _)
    change IsCadlag (fun t => f.1 (a + t) - f.1 a + f.1 a) at H
    simpa only [sub_add_cancel] using H⟩

theorem measurable_eveAfter : Measurable (fun p : ℝ≥0 × DLoc => eveAfter p.1 p.2) :=
  measurable_dloc_of_eval fun t =>
    DLoc.measurable_eval₂.comp (measurable_snd.prodMk (measurable_fst.add_const t))

noncomputable def entranceAfter (x : ℝ) (f : DLoc) : DLoc :=
  eveAfter (upperPassage x f.1).toNNReal f

theorem measurable_entranceAfter (x : ℝ) : Measurable (entranceAfter x) :=
  measurable_eveAfter.comp ((measurable_upperPassage measurable_const DLoc.measurable_eval
    (fun f : DLoc => f.2)).ennreal_toNNReal.prodMk measurable_id)

/-- The discount in Eve's ranking makes all negative entrance jumps rankable. -/
theorem ae_discountedJump_entrance {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {ρ : Measure A} {c c' : Characteristics} {ω α : ℝ}
    {y : Ω → Path} {ζ : Ω → ℝ≥0∞} {Z : A → Path}
    (hc : c.IsAdmissible ω) (hn : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    (hα : α < 0) (hy : IsDriver c' y ζ μ) (hZ : IsEntranceLaw c' α Z ρ) :
    ∀ᵐ a ∂ρ, Tendsto (discountedJump (Z a)) atTop (𝓝 0) := by
  obtain ⟨f, hf, hfe⟩ := exists_dloc_version hZ.2.1 hZ.2.2.1
  let R (a : A) := dval (entranceAfter 1 (f a))
  have hR : Measurable R := measurable_dval.comp ((measurable_entranceAfter 1).comp hf)
  have he : R =ᵐ[ρ] fun a t => Z a ((upperPassage 1 (Z a)).toNNReal + t) :=
    hfe.mono fun a ha => by simp only [R, dval, entranceAfter, eveAfter, ha]
  have hlaw := map_entrance_restart hc hs hα one_pos hy
    (spineNonLattice_of_levy_Ioi_eq_zero hc hn _ hs _ _ _ _ hy)
    (ae_signedJump_nonpos_of_shift hc hn hs hy) hZ
  rw [← Measure.map_congr he] at hlaw
  have hm : Measurable (fun w => cellProcess α 1 (y w) ⊤) :=
    Measurable.of_eval fun t => measurable_cellProcess_top (N4.measurable_driverPath hy)
      measurable_const (fun _ => one_pos) measurable_const α
  have hb : ∀ᵐ w ∂μ, eveEnvelope (cellProcess α 1 (y w) ⊤) :=
    (ae_cellProcess_le_exp hc hs hα one_pos hy).mono fun _ hw => eveEnvelope_of_eventually_le_exp hw
  have hR' : ∀ᵐ a ∂ρ, eveEnvelope (R a) := by
    apply (ae_map_iff hR.aemeasurable measurableSet_eveEnvelope).mp
    rw [hlaw]
    exact (ae_map_iff hm.aemeasurable measurableSet_eveEnvelope).mpr hb
  filter_upwards [hfe, hR'] with a ha hRa
  rw [← ha]
  exact discountedJump_tendsto_zero_of_shift_envelope (f a).2 _ hRa

/-- The label observation on the tilted law agrees with the Eve observation
on the entrance path restarted at a positive level. The same measurable age
observation is used on both sets of side families. -/
theorem map_tilted_sideObservation_eq_entranceAfter {Ω A B : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure A} {ρ : Measure B} {c c' : Characteristics} {ω α x : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : A → Path} {N : A → ℝ≥0 → ℕ} {Z : B → Path}
    (hc : c.IsAdmissible ω) (hn : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    (hα : α < 0) (hx : 0 < x)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hη : IsMarkedDriver c ω η N ν) (hZ : IsEntranceLaw c' α Z ρ)
    {f : B → DLoc} (hf : Measurable f) (hfe : ∀ᵐ b ∂ρ, (f b).1 = Z b)
    {Obs : (ℝ≥0 → Measure ℝ) × ℝ≥0 → Measure ℝ} (hObs : Measurable Obs) :
    P.map (fun p t => taggedSidePopulation (taggedPath α x (ξ p.1) (ζ p.1) p.2)
      (fun l => labelBirthTime α x (ξ p.1) (ζ p.1) p.2 l.1 l.2)
      (fun l a => Obs (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2, a)) t) =
      ((ρ.map (fun b => entranceAfter x (f b))).prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun p t => eveSidePopulation p.1.1
          (fun j z a => Obs (pop α z (ξ (p.2 j)) (ζ (p.2 j)), a)) t) := by
  let T (p : Ω × (ℕ → ℕ)) := fun t => (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1
  have hT (t : ℝ≥0) : Measurable (fun p => T p t) :=
    ((measurable_pi_apply t).comp (measurable_taggedPath h)).fst
  have hl := ae_leafBirthTime_eq_top hc hs hα hx h hP hη
  have hcad : ∀ᵐ p ∂P, IsCadlag (T p) := by
    filter_upwards [hl, ae_leafAncestor_birthTime_ne_top h hP] with p hp hpf
    exact isCadlag_taggedMass (fun u => (h.isDriver u).cadlag _) hpf hp
  obtain ⟨F, hF, hFe⟩ := exists_dloc_version hT hcad
  let hy := N13.isDriver_of_isMarkedDriver hc.2.2.2.1 hs hη
  have hEq := map_taggedMass_eq_cellProcess hc hx h hP hη
  have hm : Measurable (fun w => cellProcess α x (η w) ⊤) :=
    Measurable.of_eval fun t => measurable_cellProcess_top (N4.measurable_driverPath hy)
      measurable_const (fun _ => hx) measurable_const α
  have hb : ∀ᵐ w ∂ν, eveEnvelope (cellProcess α x (η w) ⊤) :=
    (ae_cellProcess_le_exp hc hs hα hx hy).mono fun _ hw => eveEnvelope_of_eventually_le_exp hw
  have hB : ∀ᵐ p ∂P, eveEnvelope (T p) := by
    apply (ae_map_iff (Measurable.of_eval hT).aemeasurable measurableSet_eveEnvelope).mp
    rw [hEq]
    exact (ae_map_iff hm.aemeasurable measurableSet_eveEnvelope).mpr hb
  have hdec : ∀ᵐ p ∂P, Tendsto (discountedJump (F p).1) atTop (𝓝 0) := by
    filter_upwards [hB, hFe] with p hp hpf
    exact discountedJump_tendsto_zero_of_eveEnvelope (F p).2 (hpf.symm ▸ hp)
  have hmap : P.map F = ρ.map (fun b => entranceAfter x (f b)) := by
    apply map_dloc_eq hF ((measurable_entranceAfter x).comp hf)
    have h₁ : (fun p => dval (F p)) =ᵐ[P] T := hFe
    have h₂ : (fun b => dval (entranceAfter x (f b))) =ᵐ[ρ]
        fun b t => Z b ((upperPassage x (Z b)).toNNReal + t) :=
      hfe.mono fun b hb => by simp only [dval, entranceAfter, eveAfter, hb]
    change P.map (fun p => dval (F p)) = ρ.map (fun b => dval (entranceAfter x (f b)))
    rw [Measure.map_congr h₁, Measure.map_congr h₂]
    exact map_taggedMass_eq_entranceRestart hc hn hs hα hx h hP hη hZ
  rw [map_tilted_sideObservation_eq_eveSide hx hc h hP hF hFe hl
    (ae_tilted_jumpPowerSum_ne_top hc h hP) hdec hObs, hmap]

/-- Using the original Eve labels on both sides of the comparison preserves
the restarted side law for a measurable age observation. -/
theorem map_entranceAfter_side_eq_cut {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} {ρ : Measure B} [IsFiniteMeasure ρ] {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α : ℝ)
    {f : B → DLoc} (hf : Measurable f) {a : B → ℝ≥0} (ha : Measurable a)
    (hdec : ∀ᵐ b ∂ρ, Tendsto (discountedJump (f b).1) atTop (𝓝 0))
    {Obs : (ℝ≥0 → Measure ℝ) × ℝ≥0 → Measure ℝ} (hObs : Measurable Obs) :
    ((ρ.map (fun b => eveAfter (a b) (f b))).prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p t => eveSidePopulation p.1.1 (fun j z d => Obs (pop α z (ξ (p.2 j)) (ζ (p.2 j)), d)) t) =
    (ρ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p t => cutEveSidePopulation (f p.1).1
        (fun j z d => Obs (pop α z (ξ (p.2 j)) (ζ (p.2 j)), d)) (a p.1) t) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  let R : Measure ((ℕ ⊕ ℕ) → Ω) := Measure.infinitePi fun _ => μ
  let K (z : ℝ) (w : Ω) := pop α z (ξ w) (ζ w)
  have hK : Measurable (fun p : ℝ × Ω => K p.1 p.2) :=
    (measurable_arrayPop α).comp (measurable_fst.prodMk ((measurable_drivingArray h).comp measurable_snd))
  let e (b : B) := eveAfter (a b) (f b)
  have he : Measurable e := measurable_eveAfter.comp (ha.prodMk hf)
  let Y (p : DLoc × (ℕ → Ω)) := fun t =>
    eveSidePopulation p.1.1 (fun j z d => Obs (K z (p.2 j), d)) t
  have hY : Measurable Y := Measurable.of_eval fun t =>
    measurable_eveSidePopulation measurable_fst (fun j => hObs.comp
      ((hK.comp (measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_fst.snd))).prodMk
        measurable_snd.snd)) t
  let J (b : B) := eveRestartIndex (f b) (e b) (a b)
  have hJ (j : ℕ) : Measurable (fun b => J b j) := measurable_eveRestartIndex hf he ha j
  let E (p : B × ((ℕ ⊕ ℕ) → Ω)) := (p.1, p.2 ∘ J p.1)
  let : MeasurableSingletonClass (ℕ ⊕ ℕ) := ⟨fun i => by
    cases i with
    | inl l => simpa only [image_singleton] using (measurableSet_singleton l).inl_image (β := ℕ)
    | inr j => simpa only [image_singleton] using (measurableSet_singleton j).inr_image (α := ℕ)⟩
  have hEval : Measurable (fun p : ((ℕ ⊕ ℕ) → Ω) × (ℕ ⊕ ℕ) => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hEm : Measurable E := measurable_fst.prodMk (Measurable.of_eval fun j =>
    hEval.comp (measurable_snd.prodMk ((hJ j).comp measurable_fst)))
  have hE := map_side_reindex (ν := ρ) (μ := μ)
    (ae_of_all _ fun b => eveRestartIndex_injective (f b) (e b) (a b)) hEm
  let H (p : B × (ℕ → Ω)) := fun t =>
    cutEveSidePopulation (f p.1).1 (fun j z d => Obs (K z (p.2 j), d)) (a p.1) t
  let V (p : B × ((ℕ ⊕ ℕ) → Ω)) := (p.1, p.2 ∘ (Sum.inl : ℕ → ℕ ⊕ ℕ))
  have hV : MeasurePreserving V (ρ.prod R) (ρ.prod Q) :=
    (MeasurePreserving.id ρ).prod (measurePreserving_side_reindex Sum.inl_injective)
  have hpath (b : B) (t : ℝ≥0) : (f b).1 (a b + t) = (e b).1 t := rfl
  have hEq : H ∘ V =ᵐ[ρ.prod R] Y ∘ Prod.map e id ∘ E := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hdec] with p hp
    funext t
    exact cutEveSidePopulation_eq_restart (hpath p.1) hp
      (discountedJump_tendsto_zero_of_restart (hpath p.1) hp)
      (fun j z d => Obs (K z (p.2 j), d)) t
  have hH : Measurable H := Measurable.of_eval fun t => by
    let A (p : B × (ℕ → Ω)) := a p.1 + t
    have hA : Measurable A := (ha.comp measurable_fst).add_const t
    have hf' := hf.comp (measurable_fst : Measurable (Prod.fst : B × (ℕ → Ω) → B))
    have hroot := measurable_liveAtom.comp (DLoc.measurable_eval₂.comp (hf'.prodMk hA))
    apply hroot.add
    apply measurable_sum_measure
    intro j
    have hB := (measurable_eveRank_dloc j).1.comp hf'
    have hz := (measurable_eveRank_dloc j).2.comp hf'
    have hcond := (measurableSet_lt (measurable_coe_nnreal_ennreal.comp (ha.comp measurable_fst)) hB).inter
      (measurableSet_le hB (measurable_coe_nnreal_ennreal.comp hA))
    exact (hObs.comp ((hK.comp (hz.prodMk ((measurable_pi_apply j).comp measurable_snd))).prodMk
      (hA.sub hB.ennreal_toNNReal))).ite hcond measurable_const
  change ((ρ.map e).prod Q).map Y = (ρ.prod Q).map H
  have hMap := (MeasurePreserving.prod
    (show MeasurePreserving e ρ (ρ.map e) from ⟨he, rfl⟩) (MeasurePreserving.id Q)).map_eq
  rw [← hV.map_eq, Measure.map_map hH hV.measurable,
    Measure.map_congr hEq]
  change ((ρ.map e).prod Q).map Y = (ρ.prod R).map ((Y ∘ Prod.map e id) ∘ E)
  rw [← Measure.map_map (hY.comp (he.prodMap measurable_id)) hEm, hE,
    ← Measure.map_map hY (he.prodMap measurable_id), hMap]

/-- Couple the tilted side observation with the original entrance families,
deleting births through the passage time. -/
theorem map_tilted_sideObservation_eq_entranceCut {Ω A B : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} {ν : Measure A} {ρ : Measure B} {c c' : Characteristics} {ω α x : ℝ}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {η : A → Path} {N : A → ℝ≥0 → ℕ} {Z : B → Path}
    (hc : c.IsAdmissible ω) (hn : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    (hα : α < 0) (hx : 0 < x)
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hη : IsMarkedDriver c ω η N ν) (hZ : IsEntranceLaw c' α Z ρ)
    {f : B → DLoc} (hf : Measurable f) (hfe : ∀ᵐ b ∂ρ, (f b).1 = Z b)
    {Obs : (ℝ≥0 → Measure ℝ) × ℝ≥0 → Measure ℝ} (hObs : Measurable Obs) :
    P.map (fun p t => taggedSidePopulation (taggedPath α x (ξ p.1) (ζ p.1) p.2)
      (fun l => labelBirthTime α x (ξ p.1) (ζ p.1) p.2 l.1 l.2)
      (fun l a => Obs (sideFamily α x (ξ p.1) (ζ p.1) p.2 l.1 l.2, a)) t) =
      (ρ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
        (fun p t => cutEveSidePopulation (f p.1).1
          (fun j z d => Obs (pop α z (ξ (p.2 j)) (ζ (p.2 j)), d))
          (upperPassage x (f p.1).1).toNNReal t) := by
  let _ := hZ.1
  let hy := N13.isDriver_of_isMarkedDriver hc.2.2.2.1 hs hη
  have hd : ∀ᵐ b ∂ρ, Tendsto (discountedJump (f b).1) atTop (𝓝 0) := by
    filter_upwards [hfe, ae_discountedJump_entrance hc hn hs hα hy hZ] with b hb hb'
    rwa [hb]
  have ha : Measurable (fun b => (upperPassage x (f b).1).toNNReal) :=
    ((measurable_upperPassage measurable_const DLoc.measurable_eval
      (fun f : DLoc => f.2)).ennreal_toNNReal).comp hf
  exact (map_tilted_sideObservation_eq_entranceAfter hc hn hs hα hx h hP hη hZ hf hfe hObs).trans
    (map_entranceAfter_side_eq_cut h α hf ha hd hObs)

end GrowthFragmentationMartingales.N28
