/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutDaughterPrefix
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Histories

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- A live address at the cut has no earlier recorded proper
descendant. Hence its complete descendant marks are the marks
recorded starting at the cut. -/
theorem retainedBirthMark_iff_of_live_cut {m : BMap} {cutoff n : ℕ}
    {a v : List Bool} {c : List m.Dart}
    (hc : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (bit : Bool) (h p : ℕ) :
    RetainedBirthMark m cutoff 0 (a ++ v) bit h p ↔
      RetainedBirthMark m cutoff n (a ++ v) bit h p := by
  constructor
  · rintro ⟨j, _, d, hd, hheight, hb, b, hr, hp⟩
    have H : n ≤ j := by
      by_contra! hlt
      have hpre : a <+: (a ++ v) ++ [bit] :=
        (List.prefix_append ..).trans (List.prefix_append ..)
      have hne : a ≠ (a ++ v) ++ [bit] := by
        intro h
        have H := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at H
        omega
      exact not_mem_retainedAddress_after_extension layerAlgorithm m cutoff
        (Nat.succ_le_of_lt hlt) hpre hne hr c hc
    exact ⟨j, H, d, hd, hheight, hb, b, hr, hp⟩
  · rintro ⟨j, _, d, hd, hheight, hb, b, hr, hp⟩
    exact ⟨j, Nat.zero_le _, d, hd, hheight, hb, b, hr, hp⟩

/-- Put a filling readout on the ambient height axis. Both its path
coordinates and proper descendant marks are empty before activation. -/
@[expose] def ambientizeMarkedReadout (r : ℕ) (z : RetainedMarkedReadout) : RetainedMarkedReadout :=
  (fun h a => if r ≤ h then z.1 (h - r) a else 0,
    fun a b h p => if r ≤ h then z.2 a b (h - r) p else false)

theorem measurable_ambientizeMarkedReadout (r : ℕ) : Measurable (ambientizeMarkedReadout r) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro h
    by_cases hr : r ≤ h
    · simpa only [ambientizeMarkedReadout, ite_eq_left hr, Function.comp_def] using
        (measurable_pi_apply (h - r)).comp (measurable_fst :
          Measurable (Prod.fst : RetainedMarkedReadout → ℕ → List Bool → ℝ))
    · simp only [ite_eq_right hr]
      exact measurable_const
  · apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    apply Measurable.of_eval
    intro h
    by_cases hr : r ≤ h
    · simpa only [ambientizeMarkedReadout, ite_eq_left hr, Function.comp_def] using
        (measurable_pi_apply (h - r)).comp ((measurable_pi_apply b).comp
          ((measurable_pi_apply a).comp (measurable_snd :
            Measurable (Prod.snd : RetainedMarkedReadout → List Bool → Bool → ℕ → ℕ → Bool))))
    · simp only [ite_eq_right hr]
      exact measurable_const

/-- A retained subtree's full observation, including its zero prefix
and all proper descendant marks, is recovered from the observation
at its uniform continuation and the activation height. -/
theorem finiteRetainedMarkedReadoutAt_eq_ambientize
    {m : BMap} [Finite m.Dart] {ℓ cutoff r n : ℕ} {a : List Bool} {c : List m.Dart}
    (hn : FirstSettled m r n) (hc : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hzero : ∀ h < r, ∀ v, retainedLabelAt ℓ cutoff h m (a ++ v) = 0) :
    finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a m =
      ambientizeMarkedReadout r (finiteRetainedMarkedReadoutAt ℓ cutoff n r a m) := by
  simp only [finiteRetainedMarkedReadoutAt, ite_eq_left (show Finite m.Dart from inferInstance)]
  apply Prod.ext
  · funext h v
    by_cases hh : r ≤ h
    · simp only [retainedMarkedReadout, ambientizeMarkedReadout, ite_eq_left hh, zero_add]
      rw [add_tsub_cancel_of_le hh]
    · simpa only [retainedMarkedReadout, ambientizeMarkedReadout, ite_eq_right hh, zero_add] using
        hzero h (lt_of_not_ge hh) v
  · funext v bit h p
    by_cases hh : r ≤ h
    · simp only [retainedMarkedReadout, ambientizeMarkedReadout, ite_eq_left hh, zero_add]
      rw [add_tsub_cancel_of_le hh]
      exact decide_eq_decide.mpr (retainedBirthMark_iff_of_live_cut hc bit h p)
    · simp only [retainedMarkedReadout, ambientizeMarkedReadout, ite_eq_right hh, zero_add]
      apply decide_eq_false
      intro hx
      obtain ⟨t, hnt, d, hd, hheight, _⟩ := (retainedBirthMark_iff_of_live_cut hc bit h p).mp hx
      have htr := (peel_before_firstSettled_iff (finite_hasFiniteApproximants m) hn hd).mpr
        (hheight.trans_lt (lt_of_not_ge hh))
      exact htr.not_ge hnt

/-- The ambient replay identity transfers between representatives of
the same stopped history. -/
theorem finiteRetainedMarkedReadoutAt_eq_ambientize_of_same
    {m u : BMap} [Finite m.Dart] [Finite u.Dart] {ℓ cutoff r n : ℕ} {a : List Bool}
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    (hn : FirstSettled m r n)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff n j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m n).holes[j.val], boundarySideHeight m d = r)
    (hzero : ∀ h < r, ∀ v, retainedLabelAt ℓ cutoff h m (a ++ v) = 0)
    (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)) :
    finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 a u =
      ambientizeMarkedReadout r (finiteRetainedMarkedReadoutAt ℓ cutoff n r a u) := by
  have hnu := (firstSettled_iff_of_same hs).mp hn
  obtain ⟨cy, _, hcy, _, _⟩ := cutReadout_conditions_of_same j hlabel hr hn.2 hs
  apply finiteRetainedMarkedReadoutAt_eq_ambientize hnu hcy
  intro h hh v
  obtain ⟨k, hk⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) h
  have hkn : k ≤ n := by
    by_contra! hnk
    exact hk.2 _ hnk (fun c hc d hd => (WithTop.coe_le_coe.mpr hh.le).trans (hn.1 c hc d hd))
  rw [← retainedLabelAt_eq_of_same hk (InfBoltzmann.explore_same_prefix layerAlgorithm hkn hs)]
  exact hzero h hh v

/-- On a common uniform continuation cylinder, the product filling
law determines the full ambient marked observations. This equality
retains every descendant coordinate, so it also applies after any
finite-depth projection of the two branches. -/
theorem daughterConditionalLaw_map_full_sibling_observations
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ n r cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    (hn : FirstSettled m r n)
    (j : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length) (a : Bool → List Bool)
    (hlabel : ∀ b, retainedSlotAddress layerAlgorithm m cutoff n (j b).val = some (a b))
    (hr : ∀ b, ∀ d ∈ (layerAlgorithm.explore m n).holes[(j b).val], boundarySideHeight m d = r)
    (hzero : ∀ b h, h < r → ∀ v, retainedLabelAt ℓ cutoff h m (a b ++ v) = 0)
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m n).Same
      (layerAlgorithm.explore u n)} ≠ 0) :
    (daughterConditionalLaw q ℓ m n).map
      (fun u b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a b) u) =
    (Measure.pi (fun b =>
      (boltzmannLaw q ((layerAlgorithm.explore m n).holes[(j b).val].length / 2)).map
        (finiteRetainedMarkedReadout ℓ cutoff))).map (fun z b => ambientizeMarkedReadout r (z b)) := by
  let μ := daughterConditionalLaw q ℓ m n
  let E := {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)}
  have hE : MeasurableSet E := by
    obtain ⟨R, hR⟩ := exploreEvent_ball_invariant layerAlgorithm m n
    exact measurableSet_of_ball_invariant R hR
  have ha : ∀ᵐ u ∂μ, u ∈ E ∧ Finite u.Dart := by
    exact Measure.ae_smul_measure
      ((ae_restrict_mem hE).and (ae_restrict_of_ae (P64.ae_finiteDart_boltzmannLaw q ℓ))) _
  let Y (u : BMap) (b : Bool) := finiteRetainedMarkedReadoutAt ℓ cutoff n r (a b) u
  let F (z : Bool → RetainedMarkedReadout) (b : Bool) := ambientizeMarkedReadout r (z b)
  have hY : Measurable Y :=
    measurable_pi_iff.mpr fun b => measurable_finiteRetainedMarkedReadoutAt ℓ cutoff n r (a b)
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun b => (measurable_ambientizeMarkedReadout r).comp (measurable_pi_apply b)
  have he : (fun u b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a b) u) =ᵐ[μ] F ∘ Y := by
    filter_upwards [ha] with u hu
    let : Finite u.Dart := hu.2
    have hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n) := hu.1
    funext b
    exact finiteRetainedMarkedReadoutAt_eq_ambientize_of_same (j b) hn
      (hlabel b) (hr b) (hzero b) hs
  rw [Measure.map_congr he, ← Measure.map_map hF hY]
  rw [daughterConditionalLaw_map_marked_row hq hp j a (fun _ => r) hlabel hr (fun _ => hn.2) hmass]

/-- Two fresh ordinary map seeds reproduce every ambient descendant
path and birth mark on the good common settled history of an actual
retained split. The cutoff and mass normalization stay in the
original map units throughout the reconstruction. -/
theorem measurePreserving_seeded_full_sibling_observations
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ t n cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (slot k j : Bool → ℕ)
    (hs : ∀ b, DaughterLayerStop (t + 1) (slot b) (boundarySideHeight m d) m (k b) (j b))
    (ha : ∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b))
    {ε : ℝ} (hε : ε ≤ (cutoff : ℝ) + 1)
    (hgap : ∀ b, (cutoff : ℝ) + ε ≤ daughterHalfPerim m (t + 1) (slot b) 0)
    (hgood : ∀ b, ¬ DaughterSkippedBad m t (slot b) ε)
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m n).Same
      (layerAlgorithm.explore u n)} ≠ 0)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → BMap} (hX : ∀ p > 0, MeasurePreserving (X p) σ (boltzmannLaw q p)) :
    ∃ i : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length,
      (∀ b, retainedSlotAddress layerAlgorithm m cutoff n (i b).val = some (a ++ [b])) ∧
      let p (b : Bool) := (layerAlgorithm.explore m n).holes[(i b).val].length / 2
      MeasurePreserving (fun w : Bool → V => fun b =>
        ambientizeMarkedReadout (boundarySideHeight m d + 1)
          (finiteRetainedMarkedReadout ℓ cutoff (X (p b) (w b))))
        (Measure.pi (fun _ : Bool => σ))
        ((daughterConditionalLaw q ℓ m n).map
          (fun u b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u)) := by
  have H b := exists_retainedSlotAddress_firstSettled_daughter hd (hs b) hn (ha b).2 hε (hgap b) (hgood b)
  choose i hil hih using H
  have hinj : Function.Injective i := by
    intro b b' he
    have H' := congrArg (fun k : Fin (layerAlgorithm.explore m n).holes.length =>
      retainedSlotAddress layerAlgorithm m cutoff n k.val) he
    rw [hil, hil] at H'
    simpa only [Option.some.injEq, List.append_right_inj, List.cons.injEq, and_true] using H'
  let I : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length := ⟨i, hinj⟩
  let r := boundarySideHeight m d + 1
  let p (b : Bool) := (layerAlgorithm.explore m n).holes[(i b).val].length / 2
  let Q (b : Bool) := (boltzmannLaw q (p b)).map (finiteRetainedMarkedReadout ℓ cutoff)
  let F (z : Bool → RetainedMarkedReadout) (b : Bool) := ambientizeMarkedReadout r (z b)
  refine ⟨I, hil, ?_⟩
  have hpos (b : Bool) : 0 < p b := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem (i b).isLt)
  let (b : Bool) : IsProbabilityMeasure (boltzmannLaw q (p b)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hpos b)
  let (b : Bool) : IsProbabilityMeasure (Q b) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).mpr
      inferInstance
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun b => (measurable_ambientizeMarkedReadout r).comp (measurable_pi_apply b)
  have hlaw : MeasurePreserving
      (fun w : Bool → V => fun b => finiteRetainedMarkedReadout ℓ cutoff (X (p b) (w b)))
      (Measure.pi (fun _ : Bool => σ)) (Measure.pi Q) := by
    exact measurePreserving_pi (fun _ => σ) Q fun b =>
      (Measurable.measurePreserving (measurable_finiteRetainedMarkedReadout ℓ cutoff) _).comp
        (hX _ (hpos b))
  have hz (b : Bool) (h : ℕ) (hh : h < r) (v : List Bool) :
      retainedLabelAt ℓ cutoff h m ((a ++ [b]) ++ v) = 0 :=
    retainedLabelAt_child_before_activation hd (Nat.lt_succ_iff.mp hh) (ha b) v
  have hm := daughterConditionalLaw_map_full_sibling_observations hq hp hn I
    (fun b => a ++ [b]) hil hih hz hmass
  rw [hm]
  exact (Measurable.measurePreserving hF (Measure.pi Q)).comp hlaw

/-- At a countable stopped history, the seeded update has the joint
law of the history and each selected branch's full ambient readout.
The finite set of slots may include retained branches at any depth. -/
theorem measurePreserving_restart_ambient_row_on_stopped_histories
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {ℓ cutoff : ℕ} (hℓ : 0 < ℓ)
    {A I : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Fintype I]
    {Hs : BMap → A} (hHs : Measurable Hs)
    (m : A → BMap) [∀ z, Finite (m z).Dart]
    (hp : ∀ z, (m z).perimeter = 2 * ℓ) (n : A → ℕ)
    (j : ∀ z, I ↪ Fin (layerAlgorithm.explore (m z) (n z)).holes.length)
    (a : A → I → List Bool) (r : A → I → ℕ)
    (hlabel : ∀ z i, retainedSlotAddress layerAlgorithm (m z) cutoff (n z) (j z i).val = some (a z i))
    (hr : ∀ z i, ∀ d ∈ (layerAlgorithm.explore (m z) (n z)).holes[(j z i).val],
      boundarySideHeight (m z) d = r z i)
    (hn : ∀ z i, FirstSettled (m z) (r z i) (n z))
    (hzero : ∀ z i h, h < r z i → ∀ v, retainedLabelAt ℓ cutoff h (m z) (a z i ++ v) = 0)
    (hcyl : ∀ z, ∀ᵐ u ∂boltzmannLaw q ℓ,
      Hs u = z ↔ (layerAlgorithm.explore (m z) (n z)).Same (layerAlgorithm.explore u (n z)))
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → BMap} (hX : ∀ p > 0, MeasurePreserving (X p) σ (boltzmannLaw q p)) :
    let p (z : A) (i : I) := (layerAlgorithm.explore (m z) (n z)).holes[(j z i).val].length / 2
    MeasurePreserving
      (fun w : A × (I → V) => (w.1, fun i =>
        ambientizeMarkedReadout (r w.1 i) (finiteRetainedMarkedReadout ℓ cutoff (X (p w.1 i) (w.2 i)))))
      (((boltzmannLaw q ℓ).map Hs).prod (Measure.pi (fun _ : I => σ)))
      ((boltzmannLaw q ℓ).map (fun u => (Hs u, fun i =>
        finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a (Hs u) i) u))) := by
  intro p
  let μ := boltzmannLaw q ℓ
  let Y (u : BMap) (i : I) :=
    finiteRetainedMarkedReadoutAt ℓ cutoff (n (Hs u)) (r (Hs u) i) (a (Hs u) i) u
  let Z (u : BMap) (i : I) := finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a (Hs u) i) u
  let F (z : A × (I → RetainedMarkedReadout)) :=
    (z.1, fun i => ambientizeMarkedReadout (r z.1 i) (z.2 i))
  have hF : Measurable F := measurable_fst.prodMk (Measurable.of_eval fun i =>
    measurable_from_prod_countable_right fun z =>
      (measurable_ambientizeMarkedReadout (r z i)).comp (measurable_pi_apply i))
  have hY : Measurable Y := Measurable.of_eval fun i => by
    have H : Measurable (fun z : A × BMap =>
        finiteRetainedMarkedReadoutAt ℓ cutoff (n z.1) (r z.1 i) (a z.1 i) z.2) :=
      measurable_from_prod_countable_right fun z =>
        measurable_finiteRetainedMarkedReadoutAt ℓ cutoff (n z) (r z i) (a z i)
    exact H.comp (hHs.prodMk measurable_id)
  have he : (fun u => (Hs u, Z u)) =ᵐ[μ] F ∘ (fun u => (Hs u, Y u)) := by
    filter_upwards [ae_all_iff.mpr hcyl, P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu hf
    let : Finite u.Dart := hf
    have H := (hu (Hs u)).mp rfl
    refine Prod.ext rfl (funext fun i => ?_)
    exact finiteRetainedMarkedReadoutAt_eq_ambientize_of_same (j (Hs u) i) (hn (Hs u) i)
      (hlabel (Hs u) i) (hr (Hs u) i) (hzero (Hs u) i) H
  have H := measurePreserving_restart_marked_row_on_stopped_histories hq hℓ hHs m hp n j a r
    hlabel hr (fun z i => (hn z i).2) hcyl hX
  change MeasurePreserving _ _ (μ.map fun u => (Hs u, Z u))
  rw [Measure.map_congr he, ← Measure.map_map hF (hHs.prodMk hY)]
  exact (Measurable.measurePreserving hF _).comp H

end GrowthFragmentationMartingales.T68R
