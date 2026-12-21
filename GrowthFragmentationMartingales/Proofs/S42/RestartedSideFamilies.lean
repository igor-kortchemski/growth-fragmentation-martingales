/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SideTimeMatching
public import GrowthFragmentationMartingales.Proofs.S42.LabelPopulation

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N6 N21

private theorem eveJumpTime_eq_imp {e : Path} {i j : ℕ} (h : eveJumpTime e i ≠ ⊤)
    (he : eveJumpTime e i = eveJumpTime e j) : i = j := by
  obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp h
  obtain ⟨t, ht⟩ := eveJumpTime_ne_top_iff.mp (he ▸ h)
  rw [eveJumpTime_of_rank hs, eveJumpTime_of_rank ht, ENNReal.coe_inj] at he
  exact WithTop.coe_injective (hs.2.symm.trans (he ▸ ht).2)

theorem taggedEveSideIndex_injective (enum : ℕ → ℕ × ℕ) (f : DLoc)
    (g : ℝ≥0 → ℝ × ℕ) (e : DLoc) (a : ℝ≥0) :
    Function.Injective (taggedEveSideIndex enum f g e a) := by
  apply matchSideTime_injective
  intro i j he hi
  apply eveJumpTime_eq_imp (e := e.1) (fun h => hi (by rw [h, add_top]))
  exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp he

/-- Each observation consists of the Eve mass and the side families born by that time. -/
noncomputable def eveSidePopulation (e : Path) (K : ℕ → ℝ → ℝ≥0 → Measure ℝ) (t : ℝ≥0) :
    Measure ℝ :=
  liveAtom (e t) + Measure.sum (fun j =>
    if eveJumpTime e j ≤ t then K j (eveDaughterSize e j) (t - (eveJumpTime e j).toNNReal)
    else 0)

noncomputable def taggedSidePopulation (g : ℝ≥0 → ℝ × ℕ) (B : (ℕ × ℕ) → ℝ≥0∞)
    (K : (ℕ × ℕ) → ℝ≥0 → Measure ℝ) (t : ℝ≥0) : Measure ℝ :=
  liveAtom (g t).1 + Measure.sum (fun l =>
    if B l ≤ t then K l (t - (B l).toNNReal) else 0)

private theorem sum_comp_eq_of_zero_off_range {I J : Type*} (e : I → J)
    (he : Function.Injective e) (F : J → Measure ℝ) (hF : ∀ j ∉ range e, F j = 0) :
    Measure.sum (F ∘ e) = Measure.sum F := by
  ext S hS
  simp only [Measure.sum_apply _ hS, Function.comp_apply]
  rw [show (∑' i, F (e i) S) = ∑' j : range e, F j S from
    (Equiv.ofInjective e he).tsum_eq (fun j : range e => F j S),
    tsum_subtype (range e) (fun j => F j S)]
  apply tsum_congr
  intro j
  by_cases hj : j ∈ range e <;> simp [hj, hF]

/-- On an immortal tilted realization, replacing labels by the Eve ranking
preserves the entire population obtained from the given side family arrays. -/
theorem taggedSidePopulation_eq_eveSidePopulation {α x q : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {ℓ : ℕ → ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : leafBirthTime α x y ζ ℓ = ⊤)
    (hpow : ∀ k, jumpPowerSum (cell α x y ζ (leafAncestor ℓ k)) q ⊤ ≠ ⊤)
    {f : DLoc} (hf : f.1 = fun t => (taggedPath α x y ζ ℓ t).1)
    (hdec : Tendsto (discountedJump f.1) atTop (𝓝 0))
    {enum : ℕ → ℕ × ℕ} (henum : Function.Surjective enum)
    (K : ((ℕ × ℕ) ⊕ ℕ) → ℝ → ℝ≥0 → Measure ℝ) (t : ℝ≥0) :
    taggedSidePopulation (taggedPath α x y ζ ℓ)
      (fun l => labelBirthTime α x y ζ ℓ l.1 l.2)
      (fun l => K (Sum.inl l) (labelJumpSize α x y ζ ℓ l.1 l.2)) t =
    eveSidePopulation f.1 (fun j => K (taggedEveSideIndex enum f (taggedPath α x y ζ ℓ) f 0 j)) t := by
  let G := taggedPath α x y ζ ℓ
  let I := taggedEveSideIndex enum f G f 0
  let A (l : ℕ × ℕ) : Measure ℝ :=
    if labelBirthTime α x y ζ ℓ l.1 l.2 ≤ t then
      K (Sum.inl l) (labelJumpSize α x y ζ ℓ l.1 l.2)
        (t - (labelBirthTime α x y ζ ℓ l.1 l.2).toNNReal) else 0
  let B : (ℕ × ℕ) ⊕ ℕ → Measure ℝ := Sum.elim A (fun _ => 0)
  have he (j : ℕ) {s : ℝ≥0} (hs : IsEveRank f.1 j s) :
      ∃ l, I j = Sum.inl l ∧ labelBirthTime α x y ζ ℓ l.1 l.2 = s ∧
        labelJumpSize α x y ζ ℓ l.1 l.2 = eveDaughterSize f.1 j := by
    have hh := taggedEveSideIndex_readback hy hy₀ hq hfin hlife hpow hf
      (a := 0) (fun u => by rw [zero_add]) hs henum
    simpa only [zero_add] using hh
  have hB (i : (ℕ × ℕ) ⊕ ℕ) (hi : i ∉ range I) : B i = 0 := by
    cases i with
    | inr j => rfl
    | inl l =>
      change A l = 0
      by_cases hlt : labelBirthTime α x y ζ ℓ l.1 l.2 ≤ (t : ℝ≥0∞)
      · have hb := ne_top_of_le_ne_top ENNReal.coe_ne_top hlt
        have hL : labelDaughter α x y ζ ℓ l.1 l.2 ≠ none := by
          intro h
          exact hb (by rw [labelBirthTime, h])
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hL
        let s := (labelBirthTime α x y ζ ℓ l.1 l.2).toNNReal
        have hpos : 0 < negJump f.1 s := by
          rw [hf, labelJumpSize_eq_negJump_taggedPath hy hy₀ hfin hk, labelJumpSize, hk]
          have hnext := hfin (l.1 + 1)
          rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at hnext
          exact taggedJumpSize_pos_of_mem hnext.2 (labelDaughter_some_spec hk).1
        obtain ⟨j, hj, _⟩ := exists_eveRank_of_discountedJump_tendsto_zero f.2 hdec hpos
        obtain ⟨l', hh, ht, _⟩ := he j hj
        have hEq : labelBirthTime α x y ζ ℓ l'.1 l'.2 =
            labelBirthTime α x y ζ ℓ l.1 l.2 := ht.trans (ENNReal.coe_toNNReal hb)
        exact (hi ⟨j, hh.trans (congrArg Sum.inl
          (labelBirthTime_inj_of_finite hfin hEq (hEq.trans_ne hb)))⟩).elim
      · exact ite_eq_right hlt
  have hA : Measure.sum A = Measure.sum B := by
    apply sum_comp_eq_of_zero_off_range (fun l => (Sum.inl l : (ℕ × ℕ) ⊕ ℕ)) Sum.inl_injective B
    intro i hi
    cases i with
    | inl l => exact (hi ⟨l, rfl⟩).elim
    | inr j => rfl
  have hside (j : ℕ) : B (I j) =
      if eveJumpTime f.1 j ≤ t then
        K (I j) (eveDaughterSize f.1 j) (t - (eveJumpTime f.1 j).toNNReal) else 0 := by
    by_cases hfin' : eveJumpTime f.1 j ≠ ⊤
    · obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp hfin'
      obtain ⟨l, hi, ht, hz⟩ := he j hs
      simp only [hi, B, Sum.elim_inl, A, ht, hz, eveJumpTime_of_rank hs]
    · have htop : eveJumpTime f.1 j = ⊤ := not_ne_iff.mp hfin'
      have hi : I j = Sum.inr j := by
        unfold I taggedEveSideIndex matchSideTime
        simp [htop]
      simp only [htop, hi, B, Sum.elim_inr, top_le_iff, ENNReal.coe_ne_top, ite_false]
  unfold taggedSidePopulation eveSidePopulation
  rw [show (G t).1 = f.1 t from (congrFun hf t).symm]
  congr 1
  calc
    Measure.sum A = Measure.sum B := hA
    _ = Measure.sum (B ∘ I) :=
      (sum_comp_eq_of_zero_off_range I (taggedEveSideIndex_injective enum f G f 0) B hB).symm
    _ = _ := congrArg Measure.sum (funext hside)

/-- Find a restarted Eve daughter in the original Eve ranking. -/
noncomputable def eveRestartIndex (f e : DLoc) (a : ℝ≥0) (j : ℕ) : ℕ ⊕ ℕ :=
  matchSideTime id (eveJumpTime f.1) (a + eveJumpTime e.1 j) j

theorem measurable_eveRestartIndex {A : Type*} [MeasurableSpace A]
    {f e : A → DLoc} {a : A → ℝ≥0} (hf : Measurable f) (he : Measurable e)
    (ha : Measurable a) (j : ℕ) :
    Measurable (fun w => eveRestartIndex (f w) (e w) (a w) j) :=
  measurable_matchSideTime id (fun i => (measurable_eveRank_dloc i).1.comp hf)
    ((measurable_coe_nnreal_ennreal.comp ha).add ((measurable_eveRank_dloc j).1.comp he)) j

theorem eveRestartIndex_injective (f e : DLoc) (a : ℝ≥0) :
    Function.Injective (eveRestartIndex f e a) := by
  apply matchSideTime_injective
  intro i j he hi
  apply eveJumpTime_eq_imp (e := e.1) (fun h => hi (by rw [h, add_top]))
  exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp he

private theorem negJump_eveAfter {f e : DLoc} {a s : ℝ≥0}
    (he : ∀ t, f.1 (a + t) = e.1 t) (hs : 0 < s) :
    negJump f.1 (a + s) = negJump e.1 s := by
  have H := BGW.StableTrees.leftLim_add_time_of_eq f.2 e.2 (a := a) hs (c := 0)
    (fun t => (he t).trans (zero_add _).symm)
  simp only [zero_add] at H
  unfold negJump
  rw [H, he s]

theorem discountedJump_tendsto_zero_of_restart {f e : DLoc} {a : ℝ≥0}
    (he : ∀ t, f.1 (a + t) = e.1 t)
    (hf : Tendsto (discountedJump f.1) atTop (𝓝 0)) :
    Tendsto (discountedJump e.1) atTop (𝓝 0) := by
  have ha : Tendsto (fun t : ℝ≥0 => a + t) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun t ht =>
      ht.trans (by simpa only [add_comm] using le_self_add (a := t) (b := a))
  have hl := (hf.comp ha).const_mul (Real.exp (a : ℝ))
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  change Real.exp (a : ℝ) * discountedJump f.1 (a + t) = discountedJump e.1 t
  unfold discountedJump
  rw [negJump_eveAfter he ht, ← mul_assoc, ← Real.exp_add, NNReal.coe_add]
  congr 2
  ring

/-- Every realized restarted rank uses the original daughter born at its
absolute birth time and has the same initial mass. -/
theorem eveRestartIndex_readback {f e : DLoc} {a s : ℝ≥0} {j : ℕ}
    (he : ∀ t, f.1 (a + t) = e.1 t) (hf : Tendsto (discountedJump f.1) atTop (𝓝 0))
    (hj : IsEveRank e.1 j s) :
    ∃ i : ℕ, eveRestartIndex f e a j = Sum.inl i ∧
      eveJumpTime f.1 i = (a + s : ℝ≥0) ∧ eveDaughterSize f.1 i = eveDaughterSize e.1 j := by
  have hp := (discountedJump_pos_iff e.1 s).mp hj.1
  have hs : 0 < s := pos_of_ne_zero (fun h => by simp only [h, negJump_zero, lt_irrefl] at hp)
  have hJ := negJump_eveAfter he hs
  obtain ⟨i, hi, _⟩ := exists_eveRank_of_discountedJump_tendsto_zero f.2 hf (hJ ▸ hp)
  refine ⟨i, ?_, eveJumpTime_of_rank hi, ?_⟩
  · unfold eveRestartIndex
    rw [eveJumpTime_of_rank hj, ← ENNReal.coe_add]
    refine matchSideTime_eq_inl Function.surjective_id (eveJumpTime_of_rank hi) ENNReal.coe_ne_top ?_
    intro k hk
    exact eveJumpTime_eq_imp (hk.trans_ne ENNReal.coe_ne_top) (hk.trans (eveJumpTime_of_rank hi).symm)
  · rw [eveDaughterSize_of_rank hi, eveDaughterSize_of_rank hj, hJ]

/-- Side families on the original Eve path after deleting births through the cut. -/
noncomputable def cutEveSidePopulation (f : Path) (K : ℕ → ℝ → ℝ≥0 → Measure ℝ)
    (a t : ℝ≥0) : Measure ℝ :=
  liveAtom (f (a + t)) + Measure.sum (fun i =>
    if (a : ℝ≥0∞) < eveJumpTime f i ∧ eveJumpTime f i ≤ (a + t : ℝ≥0) then
      K i (eveDaughterSize f i) (a + t - (eveJumpTime f i).toNNReal)
    else 0)

/-- Restarting Eve amounts to deleting the previously born families, shifting
the observation time and using the matched fresh samples. -/
theorem cutEveSidePopulation_eq_restart {f e : DLoc} {a : ℝ≥0}
    (he : ∀ t, f.1 (a + t) = e.1 t)
    (hf : Tendsto (discountedJump f.1) atTop (𝓝 0))
    (hd : Tendsto (discountedJump e.1) atTop (𝓝 0))
    (K : (ℕ ⊕ ℕ) → ℝ → ℝ≥0 → Measure ℝ) (t : ℝ≥0) :
    cutEveSidePopulation f.1 (fun i => K (Sum.inl i)) a t =
      eveSidePopulation e.1 (fun j => K (eveRestartIndex f e a j)) t := by
  let I := eveRestartIndex f e a
  let A (i : ℕ) : Measure ℝ :=
    if (a : ℝ≥0∞) < eveJumpTime f.1 i ∧ eveJumpTime f.1 i ≤ (a + t : ℝ≥0) then
      K (Sum.inl i) (eveDaughterSize f.1 i) (a + t - (eveJumpTime f.1 i).toNNReal)
    else 0
  let B : ℕ ⊕ ℕ → Measure ℝ := Sum.elim A (fun _ => 0)
  have hB (i : ℕ ⊕ ℕ) (hi : i ∉ range I) : B i = 0 := by
    cases i with
    | inr j => rfl
    | inl i =>
      change A i = 0
      by_cases hlt : (a : ℝ≥0∞) < eveJumpTime f.1 i ∧ eveJumpTime f.1 i ≤ (a + t : ℝ≥0)
      · have hb := ne_top_of_le_ne_top ENNReal.coe_ne_top hlt.2
        obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp hb
        have hbs : a < s := ENNReal.coe_lt_coe.mp (eveJumpTime_of_rank hs ▸ hlt.1)
        let r := s - a
        have hr : 0 < r := tsub_pos_of_lt hbs
        have heq : a + r = s := add_tsub_cancel_of_le hbs.le
        have hJ := negJump_eveAfter he hr
        rw [heq] at hJ
        have hp : 0 < negJump e.1 r := hJ ▸ (discountedJump_pos_iff _ _).mp hs.1
        obtain ⟨j, hj, _⟩ := exists_eveRank_of_discountedJump_tendsto_zero e.2 hd hp
        obtain ⟨i', hh, htime, _⟩ := eveRestartIndex_readback he hf hj
        have hite : i' = i := eveJumpTime_eq_imp (htime.trans_ne ENNReal.coe_ne_top)
          (htime.trans (heq ▸ (eveJumpTime_of_rank hs).symm))
        exact (hi ⟨j, hite ▸ hh⟩).elim
      · exact ite_eq_right hlt
  have hA : Measure.sum A = Measure.sum B :=
    sum_comp_eq_of_zero_off_range (fun i => (Sum.inl i : ℕ ⊕ ℕ)) Sum.inl_injective B
      (fun i hi => by cases i with | inl l => exact (hi ⟨l, rfl⟩).elim | inr _ => rfl)
  have hside (j : ℕ) : B (I j) =
      if eveJumpTime e.1 j ≤ t then
        K (I j) (eveDaughterSize e.1 j) (t - (eveJumpTime e.1 j).toNNReal) else 0 := by
    by_cases hj : eveJumpTime e.1 j ≠ ⊤
    · obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp hj
      obtain ⟨i, hi, ht, hz⟩ := eveRestartIndex_readback he hf hs
      have hp := (discountedJump_pos_iff e.1 s).mp hs.1
      have hsp : 0 < s := pos_of_ne_zero (fun h => by simp only [h, negJump_zero, lt_irrefl] at hp)
      change I j = Sum.inl i at hi
      rw [hi, eveJumpTime_of_rank hs]
      simp only [B, Sum.elim_inl, A, ht, hz, ENNReal.toNNReal_coe, ENNReal.coe_le_coe,
        ENNReal.coe_lt_coe, lt_add_of_pos_right _ hsp, true_and, add_le_add_iff_left,
        add_tsub_add_eq_tsub_left]
    · have htop : eveJumpTime e.1 j = ⊤ := not_ne_iff.mp hj
      have hi : I j = Sum.inr j := by unfold I eveRestartIndex matchSideTime; simp [htop]
      simp only [htop, hi, B, Sum.elim_inr, top_le_iff, ENNReal.coe_ne_top, ite_false]
  unfold cutEveSidePopulation eveSidePopulation
  rw [he t]
  congr 1
  calc
    Measure.sum A = Measure.sum B := hA
    _ = Measure.sum (B ∘ I) :=
      (sum_comp_eq_of_zero_off_range I (eveRestartIndex_injective f e a) B hB).symm
    _ = _ := congrArg Measure.sum (funext hside)

end GrowthFragmentationMartingales.N28
