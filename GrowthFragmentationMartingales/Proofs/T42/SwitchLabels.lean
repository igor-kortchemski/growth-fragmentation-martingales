/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchAlignment
public import GrowthFragmentationMartingales.Defs.Spine
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N21

open N6

/-- Size of the relinquished branch as read from the stopped mother, at a
rank in her prefix. At the cut use the mother's mass. -/
@[expose] noncomputable def prefixSideSize (s : ℝ≥0) (f : Path) (k : ℕ) : ℝ :=
  if negJumpTime f k = (s : ℝ≥0∞) then f s else negJumpSize f k

/-- P7 label order computed entirely from the path through the switch. -/
@[expose] noncomputable def prefixSideRank (s : ℝ≥0) (f : Path) (k : ℕ) : ℕ∞ :=
  {j | negJumpTime f j ≠ ⊤ ∧ (prefixSideSize s f k < prefixSideSize s f j ∨
    (prefixSideSize s f j = prefixSideSize s f k ∧ negJumpTime f k < negJumpTime f j))}.encard

theorem measurable_prefixSideSize_pair (k : ℕ) :
    Measurable (fun p : ℝ≥0 × DLoc => prefixSideSize p.1 p.2.1 k) := by
  have ht := (measurable_rankedNegJump_dloc k).1.comp
    (measurable_snd : Measurable (Prod.snd : ℝ≥0 × DLoc → DLoc))
  have hz := (measurable_rankedNegJump_dloc k).2.comp
    (measurable_snd : Measurable (Prod.snd : ℝ≥0 × DLoc → DLoc))
  exact (DLoc.measurable_eval₂.comp (measurable_snd.prodMk measurable_fst)).ite
    (measurableSet_eq_fun ht (measurable_coe_nnreal_ennreal.comp measurable_fst)) hz

theorem measurable_prefixSideSize {α x : ℝ} (hx : 0 < x) (k : ℕ) :
    Measurable (fun H => prefixSideSize (switchAge α x H) (switchPrefix α hx H).1 k) := by
  have hf := measurable_switchPrefix α hx
  have hs := measurable_switchAge α x
  have ht := (measurable_rankedNegJump_dloc k).1.comp hf
  have hz := (measurable_rankedNegJump_dloc k).2.comp hf
  exact (DLoc.measurable_eval₂.comp (hf.prodMk hs)).ite
    (measurableSet_eq_fun ht (measurable_coe_nnreal_ennreal.comp hs)) hz

theorem measurable_prefixSideRank_pair (k : ℕ) :
    Measurable (fun p : ℝ≥0 × DLoc => prefixSideRank p.1 p.2.1 k) := by
  have ht (j : ℕ) := (measurable_rankedNegJump_dloc j).1.comp
    (measurable_snd : Measurable (Prod.snd : ℝ≥0 × DLoc → DLoc))
  have hz (j : ℕ) := measurable_prefixSideSize_pair j
  apply measurable_encard.comp
  apply Measurable.of_mem
  intro j
  exact ((measurableSet_eq_fun (ht j) measurable_const).compl.inter
    ((measurableSet_lt (hz k) (hz j)).union ((measurableSet_eq_fun (hz j) (hz k)).inter
      (measurableSet_lt (ht k) (ht j))))).mem

theorem measurable_prefixSideRank {α x : ℝ} (hx : 0 < x) (k : ℕ) :
    Measurable (fun H => prefixSideRank (switchAge α x H) (switchPrefix α hx H).1 k) := by
  have ht (j : ℕ) := (measurable_rankedNegJump_dloc j).1.comp (measurable_switchPrefix α hx)
  have hz (j : ℕ) := measurable_prefixSideSize (α := α) hx j
  apply measurable_encard.comp
  apply Measurable.of_mem
  intro j
  exact ((measurableSet_eq_fun (ht j) measurable_const).compl.inter
    ((measurableSet_lt (hz k) (hz j)).union ((measurableSet_eq_fun (hz j) (hz k)).inter
      (measurableSet_lt (ht k) (ht j))))).mem

/-- Original daughter ranks through the selected birth and the ranks in the
stopped prefix yield the same P7 labels. -/
theorem exists_equiv_switchPrefix_labels {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n : ℕ} (d : KilledDriver) (i : JumpCutIndex) {z : ℝ}
    (hz : 0 < z) (hq : 0 ≤ q) (hl : jumpCut i d.1.1 < d.2) :
    let f := motherPath α z d
    let H := jumpCutHistory i d.1
    let s := switchAge α z H
    let before := (switchPrefix α hz H).1
    cell α x y ζ (leafAncestor ℓ n) = f →
    negJumpTime f (ℓ n) = (s : ℝ≥0∞) → jumpPowerSum f q ⊤ ≠ ⊤ →
    ∃ e : {j : ℕ // negJumpTime before j ≠ ⊤} ≃ labelSet α x y ζ ℓ n,
      ∀ k, negJumpTime f (e k) = negJumpTime before k ∧
        taggedJumpSize α x y ζ ℓ n (e k) = prefixSideSize s before k ∧
        labelRank α x y ζ ℓ n (e k) = prefixSideRank s before k := by
  let f := motherPath α z d
  let H := jumpCutHistory i d.1
  let s := switchAge α z H
  let before := (switchPrefix α hz H).1
  dsimp only
  intro hcell hcut hfin
  change cell α x y ζ (leafAncestor ℓ n) = f at hcell
  change negJumpTime f (ℓ n) = (s : ℝ≥0∞) at hcut
  obtain ⟨e, he⟩ := exists_equiv_switchPrefix (α := α) hz hq i d hl hfin
  have hset : labelSet α x y ζ ℓ n = {j | negJumpTime f j ≤ (s : ℝ≥0∞)} := by
    ext j
    simp only [labelSet, hcell, hcut, mem_ofPred_eq]
  let e' : {j : ℕ // negJumpTime before j ≠ ⊤} ≃ labelSet α x y ζ ℓ n :=
    e.trans (Equiv.subtypeEquivRight fun j => by rw [hset]; rfl)
  have ht (k : {j : ℕ // negJumpTime before j ≠ ⊤}) :
      negJumpTime f (e' k) = negJumpTime before k := (he k).1
  have hf : before s = f s := by
    have hh := congrFun (switchPrefix_jumpCutHistory (α := α) hz i d hl) s
    change before s = f (min s s) at hh
    rwa [min_self] at hh
  have hs (k : {j : ℕ // negJumpTime before j ≠ ⊤}) :
      taggedJumpSize α x y ζ ℓ n (e' k) = prefixSideSize s before k := by
    have hk : (e' k).1 = ℓ n ↔ negJumpTime before k = (s : ℝ≥0∞) := by
      rw [← ht k, ← hcut]
      refine ⟨congrArg (negJumpTime f), rank_eq_of_time_eq ((ht k).trans_ne k.2)⟩
    rw [taggedJumpSize, prefixSideSize, hcell]
    by_cases h : (e' k).1 = ℓ n
    · rw [ite_eq_left h, ite_eq_left (hk.mp h), h, hcut, ENNReal.toNNReal_coe, hf]
    · rw [ite_eq_right h, ite_eq_right (mt hk.mpr h)]
      exact (he k).2
  refine ⟨e', fun k => ⟨ht k, hs k, ?_⟩⟩
  let P (j : ℕ) := prefixSideSize s before k < prefixSideSize s before j ∨
    (prefixSideSize s before j = prefixSideSize s before k ∧ negJumpTime before k < negJumpTime before j)
  let T (j : ℕ) := taggedJumpSize α x y ζ ℓ n (e' k) < taggedJumpSize α x y ζ ℓ n j ∨
    (taggedJumpSize α x y ζ ℓ n j = taggedJumpSize α x y ζ ℓ n (e' k) ∧ negJumpTime f (e' k) < negJumpTime f j)
  have hsub (j : {j : ℕ // negJumpTime before j ≠ ⊤}) : P j ↔ T (e' j) := by
    unfold P T
    rw [hs k, hs j, ht k, ht j]
  let S := {j | negJumpTime before j ≠ ⊤ ∧ P j}
  let Z := {j | j ∈ labelSet α x y ζ ℓ n ∧ T j}
  let ee : S ≃ Z :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun j => negJumpTime before j ≠ ⊤) P).symm.trans
      ((e'.subtypeEquiv hsub).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun j => j ∈ labelSet α x y ζ ℓ n) T))
  unfold labelRank prefixSideRank
  rw [hcell]
  exact (Set.encard_congr ee).symm

/-- Two distinct realized prefix births cannot have the same finite P7 label. -/
theorem prefixSideRank_inj {s : ℝ≥0} {f : Path} {k l r : ℕ}
    (hk : negJumpTime f k ≠ ⊤) (hl : negJumpTime f l ≠ ⊤)
    (hkr : prefixSideRank s f k = r) (hlr : prefixSideRank s f l = r) : k = l := by
  let z := prefixSideSize s f
  let b := negJumpTime f
  let P (k : ℕ) := {j | b j ≠ ⊤ ∧ (z k < z j ∨ (z j = z k ∧ b k < b j))}
  have hss {a v : ℕ} (h : v ∈ P a) : P v ⊂ P a := by
    refine Set.ssubset_iff_exists.mpr ⟨?_, v, h, ?_⟩
    · intro w hw
      rcases h with ⟨_, h | ⟨h, ht⟩⟩ <;> rcases hw with ⟨hw, hh | ⟨hh, ht'⟩⟩
      · exact ⟨hw, Or.inl (h.trans hh)⟩
      · exact ⟨hw, Or.inl (hh ▸ h)⟩
      · exact ⟨hw, Or.inl (h ▸ hh)⟩
      · exact ⟨hw, Or.inr ⟨hh.trans h, ht.trans ht'⟩⟩
    · simp [P]
  have hcard {a v : ℕ} (ha : (P a).encard = r) (hv : (P v).encard = r) (h : v ∈ P a) : False :=
    ((finite_of_encard_eq_coe hv).encard_lt_encard (hss h)).ne (hv.trans ha.symm)
  rcases lt_trichotomy (z k) (z l) with h | h | h
  · exact (hcard hkr hlr ⟨hl, Or.inl h⟩).elim
  · rcases lt_trichotomy (b k) (b l) with h' | h' | h'
    · exact (hcard hkr hlr ⟨hl, Or.inr ⟨h.symm, h'⟩⟩).elim
    · exact rank_eq_of_time_eq hk h'
    · exact (hcard hlr hkr ⟨hk, Or.inr ⟨h, h'⟩⟩).elim
  · exact (hcard hlr hkr ⟨hk, Or.inl h⟩).elim

/-- Prefix index of a P7 label, encoded by its successor. Zero denotes an
absent label. -/
@[expose] noncomputable def prefixSideIndex (s : ℝ≥0) (f : Path) (r : ℕ) : ℕ :=
  open Classical in
  if h : ∃ k, negJumpTime f k ≠ ⊤ ∧ prefixSideRank s f k = r then h.choose + 1 else 0

theorem prefixSideIndex_eq_succ_iff {s : ℝ≥0} {f : Path} {r k : ℕ} :
    prefixSideIndex s f r = k + 1 ↔ negJumpTime f k ≠ ⊤ ∧ prefixSideRank s f k = r := by
  unfold prefixSideIndex
  split_ifs with h
  · constructor
    · intro hk
      have he := Nat.succ.inj hk
      rw [← he]
      exact h.choose_spec
    · rintro ⟨hk, hkr⟩
      rw [prefixSideRank_inj h.choose_spec.1 hk h.choose_spec.2 hkr]
  · exact ⟨fun hk => hk.elim, fun hk => (h ⟨k, hk⟩).elim⟩

theorem measurable_prefixSideIndex_pair (r : ℕ) :
    Measurable (fun p : ℝ≥0 × DLoc => prefixSideIndex p.1 p.2.1 r) := by
  have h (k : ℕ) : MeasurableSet {p : ℝ≥0 × DLoc | negJumpTime p.2.1 k ≠ ⊤ ∧
        prefixSideRank p.1 p.2.1 k = r} :=
    ((measurableSet_eq_fun ((measurable_rankedNegJump_dloc k).1.comp measurable_snd)
      measurable_const).compl).inter (measurableSet_eq_fun (measurable_prefixSideRank_pair k)
        measurable_const)
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
    have hguard : MeasurableSet {p : ℝ≥0 × DLoc | ∃ k : ℕ,
        negJumpTime p.2.1 k ≠ ⊤ ∧ prefixSideRank p.1 p.2.1 k = r} := by
      simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion h
    convert hguard.compl using 1
    ext p
    change prefixSideIndex p.1 p.2.1 r = 0 ↔ ¬ _
    unfold prefixSideIndex
    split_ifs <;> simp_all
  | succ k =>
    convert h k using 1
    ext p
    exact prefixSideIndex_eq_succ_iff

theorem measurable_prefixSideIndex {α x : ℝ} (hx : 0 < x) (r : ℕ) :
    Measurable (fun H => prefixSideIndex (switchAge α x H) (switchPrefix α hx H).1 r) := by
  apply measurable_to_countable'
  intro k
  cases k with
  | zero =>
    have hguard : MeasurableSet {H : ℝ≥0 × DLoc | ∃ k : ℕ,
        negJumpTime (switchPrefix α hx H).1 k ≠ ⊤ ∧
        prefixSideRank (switchAge α x H) (switchPrefix α hx H).1 k = r} := by
      simp only [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro k
      exact ((measurableSet_eq_fun
        ((measurable_rankedNegJump_dloc k).1.comp (measurable_switchPrefix α hx))
        measurable_const).compl).inter (measurableSet_eq_fun
          (measurable_prefixSideRank hx k) measurable_const)
    convert hguard.compl using 1
    ext H
    change prefixSideIndex (switchAge α x H) (switchPrefix α hx H).1 r = 0 ↔ ¬ _
    unfold prefixSideIndex
    split_ifs <;> simp_all
  | succ k =>
    have h : MeasurableSet {H : ℝ≥0 × DLoc | negJumpTime (switchPrefix α hx H).1 k ≠ ⊤ ∧
        prefixSideRank (switchAge α x H) (switchPrefix α hx H).1 k = r} :=
      ((measurableSet_eq_fun ((measurable_rankedNegJump_dloc k).1.comp (measurable_switchPrefix α hx))
        measurable_const).compl).inter (measurableSet_eq_fun (measurable_prefixSideRank hx k)
          measurable_const)
    convert h using 1
    ext H
    exact prefixSideIndex_eq_succ_iff

/-- The measured prefix index identifies the same birth age and relinquished
mass as a realized label from the full cell system. -/
theorem prefixSideIndex_of_labelDaughter {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ} (d : KilledDriver) (i : JumpCutIndex) {z : ℝ}
    (hz : 0 < z) (hq : 0 ≤ q) (hl : jumpCut i d.1.1 < d.2) :
    let f := motherPath α z d
    let H := jumpCutHistory i d.1
    let s := switchAge α z H
    let before := (switchPrefix α hz H).1
    cell α x y ζ (leafAncestor ℓ n) = f →
    negJumpTime f (ℓ n) = (s : ℝ≥0∞) → jumpPowerSum f q ⊤ ≠ ⊤ →
    labelDaughter α x y ζ ℓ n r = some j →
    ∃ k, prefixSideIndex s before r = k + 1 ∧ negJumpTime before k = negJumpTime f j ∧
      prefixSideSize s before k = labelJumpSize α x y ζ ℓ n r := by
  dsimp only
  intro hcell hcut hfin hj
  obtain ⟨e, he⟩ := exists_equiv_switchPrefix_labels d i hz hq hl hcell hcut hfin
  have hlabel : j ∈ labelSet α x y ζ ℓ n ∧ labelRank α x y ζ ℓ n j = r := by
    unfold labelDaughter at hj
    split_ifs at hj with h
    · have hje := Option.some.inj hj
      exact hje ▸ h.choose_spec
  let k := e.symm ⟨j, hlabel.1⟩
  have hk : e k = ⟨j, hlabel.1⟩ := e.apply_symm_apply _
  have hh := he k
  rw [hk] at hh
  refine ⟨k, prefixSideIndex_eq_succ_iff.mpr ⟨k.2, hh.2.2.symm.trans hlabel.2⟩, hh.1.symm, ?_⟩
  rw [labelJumpSize, hj]
  exact hh.2.1.symm

/-- Unrepresented labels in the original cell system are exactly the missing
indices in the stopped prefix. -/
theorem prefixSideIndex_eq_zero_iff_labelDaughter_eq_none
    {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r : ℕ} (d : KilledDriver) (i : JumpCutIndex) {z : ℝ}
    (hz : 0 < z) (hq : 0 ≤ q) (hl : jumpCut i d.1.1 < d.2) :
    let f := motherPath α z d
    let H := jumpCutHistory i d.1
    let s := switchAge α z H
    let before := (switchPrefix α hz H).1
    cell α x y ζ (leafAncestor ℓ n) = f →
    negJumpTime f (ℓ n) = (s : ℝ≥0∞) → jumpPowerSum f q ⊤ ≠ ⊤ →
    (prefixSideIndex s before r = 0 ↔ labelDaughter α x y ζ ℓ n r = none) := by
  dsimp only
  intro hcell hcut hfin
  obtain ⟨e, he⟩ := exists_equiv_switchPrefix_labels d i hz hq hl hcell hcut hfin
  have hex : (∃ k, negJumpTime (switchPrefix α hz (jumpCutHistory i d.1)).1 k ≠ ⊤ ∧
      prefixSideRank (switchAge α z (jumpCutHistory i d.1)) (switchPrefix α hz (jumpCutHistory i d.1)).1 k = r) ↔
      ∃ j ∈ labelSet α x y ζ ℓ n, labelRank α x y ζ ℓ n j = r := by
    constructor
    · rintro ⟨k, hk, hr⟩
      exact ⟨e ⟨k, hk⟩, (e ⟨k, hk⟩).2, (he ⟨k, hk⟩).2.2.trans hr⟩
    · rintro ⟨j, hj, hr⟩
      let k := e.symm ⟨j, hj⟩
      have hh := (he k).2.2
      rw [e.apply_symm_apply] at hh
      exact ⟨k, k.2, hh.symm.trans hr⟩
  unfold prefixSideIndex labelDaughter
  by_cases h : ∃ j ∈ labelSet α x y ζ ℓ n, labelRank α x y ζ ℓ n j = r
  · rw [dite_eq_left (hex.mpr h), dite_eq_left h]
    simp
  · rw [dite_eq_right (mt hex.mp h), dite_eq_right h]
    simp

end GrowthFragmentationMartingales.N21
