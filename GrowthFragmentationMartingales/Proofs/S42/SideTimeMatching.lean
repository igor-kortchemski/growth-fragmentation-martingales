/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.TaggedIntervalRanks
public import GrowthFragmentationMartingales.Proofs.S42.JointSideLaw
public import GrowthFragmentationMartingales.Proofs.S42.EveRank
public import BGW.StableTrees.LadderJumpEstimateAux

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N21

/-- Select the first matching finite time in a countable enumeration.
An unmatched input receives a separate index for its independent sample. -/
noncomputable def matchSideTime {I : Type*} (e : ℕ → I) (T : I → ℝ≥0∞)
    (s : ℝ≥0∞) (j : ℕ) : I ⊕ ℕ :=
  open Classical in
  if h : ∃ k, T (e k) = s ∧ s ≠ ⊤ then Sum.inl (e (Nat.find h)) else Sum.inr j

theorem matchSideTime_eq_inl {I : Type*} {e : ℕ → I} (he : Function.Surjective e)
    {T : I → ℝ≥0∞} {s : ℝ≥0∞} {j : ℕ} {i : I} (ht : T i = s) (hs : s ≠ ⊤)
    (hu : ∀ i', T i' = s → i' = i) : matchSideTime e T s j = Sum.inl i := by
  obtain ⟨k, rfl⟩ := he i
  have hh : ∃ l, T (e l) = s ∧ s ≠ ⊤ := ⟨k, ht, hs⟩
  rw [matchSideTime, dite_eq_left hh, hu _ (Nat.find_spec hh).1]

theorem matchSideTime_injective {I : Type*} (e : ℕ → I) (T : I → ℝ≥0∞)
    (S : ℕ → ℝ≥0∞)
    (hS : ∀ j k, S j = S k → S j ≠ ⊤ → j = k) :
    Function.Injective (fun j => matchSideTime e T (S j) j) := by
  intro i j hh
  change matchSideTime e T (S i) i = matchSideTime e T (S j) j at hh
  unfold matchSideTime at hh
  split_ifs at hh with hi hj hj
  · have he := Sum.inl.inj hh
    have hi' := (Nat.find_spec hi).1
    rw [he, (Nat.find_spec hj).1] at hi'
    exact hS i j hi'.symm (Nat.find_spec hi).2
  · cases hh
    rfl

/-- Measurable matching depends only on the two sequences of times. -/
theorem measurable_matchSideTime {A I : Type*} [MeasurableSpace A]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (e : ℕ → I) {T : A → I → ℝ≥0∞} {S : A → ℝ≥0∞}
    (hT : ∀ i, Measurable (fun w => T w i)) (hS : Measurable S) (j : ℕ) :
    Measurable (fun w => matchSideTime e (T w) (S w) j) := by
  classical
  let C (k : ℕ) := {w : A | T w (e k) = S w ∧ S w ≠ ⊤}
  have hC (k : ℕ) : MeasurableSet (C k) :=
    (measurableSet_eq_fun (hT _) hS).inter (measurableSet_eq_fun hS measurable_const).compl
  let D (k : ℕ) := C k ∩ (⋃ l : Fin k, C l)ᶜ
  have hD (k : ℕ) : MeasurableSet (D k) := (hC k).inter
    (MeasurableSet.iUnion fun l : Fin k => hC l).compl
  have hmin (w : A) (h : ∃ k, w ∈ C k) : w ∈ D (Nat.find h) := by
    refine ⟨Nat.find_spec h, ?_⟩
    intro he
    obtain ⟨l, hl⟩ := mem_iUnion.mp he
    exact Nat.find_min h l.2 hl
  have hfirst (w : A) (k : ℕ) (hw : w ∈ D k) :
      matchSideTime e (T w) (S w) j = Sum.inl (e k) := by
    let h : ∃ k, T w (e k) = S w ∧ S w ≠ ⊤ := ⟨k, hw.1⟩
    have he : Nat.find h = k := by
      apply le_antisymm (Nat.find_min' h hw.1)
      by_contra! hlt
      exact hw.2 (mem_iUnion.mpr ⟨⟨Nat.find h, hlt⟩, Nat.find_spec h⟩)
    rw [matchSideTime, dite_eq_left h, he]
  apply measurable_to_countable'
  intro z
  cases z with
  | inl i =>
    change MeasurableSet {w | matchSideTime e (T w) (S w) j = Sum.inl i}
    have he : {w | matchSideTime e (T w) (S w) j = Sum.inl i} =
        ⋃ k : {k : ℕ // e k = i}, D k.1 := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hw
        by_cases h : ∃ k, T w (e k) = S w ∧ S w ≠ ⊤
        · have hh := hfirst w (Nat.find h) (hmin w h)
          exact ⟨⟨Nat.find h, Sum.inl.inj (hh.symm.trans hw)⟩, hmin w h⟩
        · rw [matchSideTime, dite_eq_right h] at hw
          cases hw
      · rintro ⟨⟨k, hk⟩, hw⟩
        rw [hfirst w k hw, hk]
    rw [he]
    exact MeasurableSet.iUnion fun k => hD k.1
  | inr i =>
    change MeasurableSet {w | matchSideTime e (T w) (S w) j = Sum.inr i}
    by_cases hi : j = i
    · have he : {w | matchSideTime e (T w) (S w) j = Sum.inr i} = (⋃ k, C k)ᶜ := by
        ext w
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
        change _ ↔ ¬ ∃ k, T w (e k) = S w ∧ S w ≠ ⊤
        by_cases h : ∃ k, T w (e k) = S w ∧ S w ≠ ⊤
        · rw [matchSideTime, dite_eq_left h]
          simp [h]
        · rw [matchSideTime, dite_eq_right h]
          simp [hi, h]
      rw [he]
      exact (MeasurableSet.iUnion hC).compl
    · convert MeasurableSet.empty (α := A) using 1
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false]
      unfold matchSideTime
      split_ifs <;> simp [hi]

/-- A realized label birth occurs strictly after the start of its
generation and no later than its terminating switch. -/
theorem labelBirthTime_mem_Ioc {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ} (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hj : labelDaughter α x y ζ ℓ n r = some j) :
    labelBirthTime α x y ζ ℓ n r ∈
      Ioc (birthTime α x y ζ (leafAncestor ℓ n)) (birthTime α x y ζ (leafAncestor ℓ (n + 1))) := by
  let f := cell α x y ζ (leafAncestor ℓ n)
  have he : birthTime α x y ζ (leafAncestor ℓ (n + 1)) =
      birthTime α x y ζ (leafAncestor ℓ n) + negJumpTime f (ℓ n) := by
    rw [leafAncestor_succ, birthTime]
  have hτ : negJumpTime f (ℓ n) ≠ ⊤ := by
    have hh := hfin (n + 1)
    rw [he, ENNReal.add_ne_top] at hh
    exact hh.2
  have hm := (labelDaughter_some_spec hj).1
  change negJumpTime f j ≤ negJumpTime f (ℓ n) at hm
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top hτ hm)
  have hs₀ : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    exact (lt_irrefl _) (by simpa only [negJump_zero] using hs.1)
  rw [labelBirthTime, hj]
  change birthTime α x y ζ (leafAncestor ℓ n) + negJumpTime f j ∈ Ioc _ _
  refine ⟨?_, ?_⟩
  · rw [negJumpTime_of_rank hs]
    exact ENNReal.lt_add_right (hfin n) (ENNReal.coe_pos.mpr hs₀).ne'
  · rw [he]
    exact add_le_add le_rfl hm

/-- Each finite time of the tilted side families has a unique label,
even across generations. -/
theorem labelBirthTime_inj_of_finite {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    {i j : ℕ × ℕ} (he : labelBirthTime α x y ζ ℓ i.1 i.2 = labelBirthTime α x y ζ ℓ j.1 j.2)
    (hf : labelBirthTime α x y ζ ℓ i.1 i.2 ≠ ⊤) : i = j := by
  cases hi : labelDaughter α x y ζ ℓ i.1 i.2 with
  | none => exact (hf (by simp [labelBirthTime, hi])).elim
  | some a =>
    cases hj : labelDaughter α x y ζ ℓ j.1 j.2 with
    | none => exact (hf (he.trans (by simp [labelBirthTime, hj]))).elim
    | some b =>
      have hmi := labelBirthTime_mem_Ioc hfin hi
      have hmj := labelBirthTime_mem_Ioc hfin hj
      have hn : i.1 = j.1 := by
        rcases lt_trichotomy i.1 j.1 with h | h | h
        · exact (hmj.1.not_ge (he ▸ hmi.2.trans
            (monotone_leafAncestor_birthTime (Nat.succ_le_of_lt h)))).elim
        · exact h
        · exact (hmi.1.not_ge (he.symm ▸ hmj.2.trans
            (monotone_leafAncestor_birthTime (Nat.succ_le_of_lt h)))).elim
      have ha : a = b := by
        have hti : negJumpTime (cell α x y ζ (leafAncestor ℓ i.1)) a ≠ ⊤ := by
          intro h
          apply hf
          rw [labelBirthTime, hi]
          change birthTime α x y ζ (leafAncestor ℓ i.1) +
            negJumpTime (cell α x y ζ (leafAncestor ℓ i.1)) a = _
          rw [h, add_top]
        apply rank_eq_of_time_eq hti
        rw [labelBirthTime, hi, labelBirthTime, hj] at he
        change birthTime α x y ζ (leafAncestor ℓ i.1) +
              negJumpTime (cell α x y ζ (leafAncestor ℓ i.1)) a =
            birthTime α x y ζ (leafAncestor ℓ j.1) +
              negJumpTime (cell α x y ζ (leafAncestor ℓ j.1)) b at he
        rw [← hn, ENNReal.add_right_inj (hfin i.1)] at he
        exact he
      refine Prod.ext hn ?_
      have hl := (labelDaughter_some_spec hi).2
      have hr := (labelDaughter_some_spec hj).2
      rw [hn, ha, hr] at hl
      exact WithTop.coe_injective hl.symm

/-- For an immortal tagged path, every negative jump belongs to a unique
generation interval and is a realized label time. -/
theorem exists_labelBirthTime_of_taggedJump {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : leafBirthTime α x y ζ ℓ = ⊤)
    (hpow : ∀ k, jumpPowerSum (cell α x y ζ (leafAncestor ℓ k)) q ⊤ ≠ ⊤)
    {s : ℝ≥0} (hs : 0 < negJump (fun t => (taggedPath α x y ζ ℓ t).1) s) :
    ∃! l : ℕ × ℕ, labelBirthTime α x y ζ ℓ l.1 l.2 = s := by
  classical
  have hs₀ : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    exact (lt_irrefl _) (by simpa only [negJump_zero] using hs)
  have hex : ∃ k, (s : ℝ≥0∞) ≤ birthTime α x y ζ (leafAncestor ℓ k) := by
    have hlt : (s : ℝ≥0∞) < leafBirthTime α x y ζ ℓ := hlife ▸ ENNReal.coe_lt_top
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
    exact ⟨k, hk.le⟩
  have hFirst := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, leafAncestor_zero, birthTime] at hFirst
    exact (not_le_of_gt (ENNReal.coe_pos.mpr hs₀) hFirst).elim
  | succ n =>
    have hleft := lt_of_not_ge (Nat.find_min hex (m := n) (by rw [he]; exact Nat.lt_succ_self n))
    rw [he] at hFirst
    have hmem : s ∈ Ioc (birthTime α x y ζ (leafAncestor ℓ n)).toNNReal
        (birthTime α x y ζ (leafAncestor ℓ (n + 1))).toNNReal := by
      refine ⟨ENNReal.coe_lt_coe.mp ?_, ENNReal.coe_le_coe.mp ?_⟩
      · rwa [ENNReal.coe_toNNReal (hfin n)]
      · rwa [ENNReal.coe_toNNReal (hfin (n + 1))]
    obtain ⟨r, j, _, hr⟩ := exists_labelDaughter_at_taggedJump hy hq hfin (hpow n) hmem hs
    refine ⟨(n, r), hr, fun l hl => ?_⟩
    exact labelBirthTime_inj_of_finite hfin (hl.trans hr.symm) (hl.trans_ne ENNReal.coe_ne_top)

/-- The restarted Eve birth of a finite discounted rank matches a
unique tilted label, with the same relinquished mass. -/
theorem existsUnique_label_of_restartedEveRank {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : leafBirthTime α x y ζ ℓ = ⊤)
    (hpow : ∀ k, jumpPowerSum (cell α x y ζ (leafAncestor ℓ k)) q ⊤ ≠ ⊤)
    {e : Path} {a s : ℝ≥0}
    (hcad : IsCadlag (fun t => (taggedPath α x y ζ ℓ t).1)) (hecad : IsCadlag e)
    (he : ∀ t, (taggedPath α x y ζ ℓ (a + t)).1 = e t)
    {j : ℕ} (hj : IsEveRank e j s) :
    ∃! l : ℕ × ℕ, labelBirthTime α x y ζ ℓ l.1 l.2 = (a + s : ℝ≥0) ∧
      labelJumpSize α x y ζ ℓ l.1 l.2 = eveDaughterSize e j := by
  have hp := (discountedJump_pos_iff e s).mp hj.1
  have hs : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    simp only [negJump_zero] at hp
    exact (lt_irrefl _ hp).elim
  have hleft := BGW.StableTrees.leftLim_add_time_of_eq hcad hecad (a := a) hs (c := 0)
    (fun t => (he t).trans (zero_add _).symm)
  simp only [zero_add] at hleft
  have hJ : negJump (fun t => (taggedPath α x y ζ ℓ t).1) (a + s) = negJump e s := by
    unfold negJump
    simp only [he, hleft]
  obtain ⟨l, hl, huniq⟩ := exists_labelBirthTime_of_taggedJump hy hq hfin hlife hpow
    (show 0 < negJump (fun t => (taggedPath α x y ζ ℓ t).1) (a + s) by rwa [hJ])
  have hls : (labelBirthTime α x y ζ ℓ l.1 l.2).toNNReal = a + s := by
    rw [hl, ENNReal.toNNReal_coe]
  have hL : labelDaughter α x y ζ ℓ l.1 l.2 ≠ none := by
    intro hn
    rw [labelBirthTime, hn] at hl
    exact ENNReal.coe_ne_top hl.symm
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hL
  have hsize := labelJumpSize_eq_negJump_taggedPath hy hy₀ hfin hk
  rw [hls, hJ, ← eveDaughterSize_of_rank hj] at hsize
  exact ⟨l, ⟨hl, hsize.symm⟩, fun l' hl' => huniq l' hl'.1⟩

/-- Match a restarted Eve rank using only the two observed paths and the
absolute time at which the restart takes place. -/
noncomputable def taggedEveSideIndex (enum : ℕ → ℕ × ℕ)
    (f : BGW.Skorokhod.DLoc) (g : ℝ≥0 → ℝ × ℕ)
    (e : BGW.Skorokhod.DLoc) (a : ℝ≥0) (j : ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  matchSideTime enum (fun l => taggedIntervalRank f g l.1 l.2) (a + eveJumpTime e.1 j) j

theorem measurable_taggedEveSideIndex {A : Type*} [MeasurableSpace A] (enum : ℕ → ℕ × ℕ)
    {f e : A → BGW.Skorokhod.DLoc} {g : A → ℝ≥0 → ℝ × ℕ} {a : A → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) (he : Measurable e) (ha : Measurable a) (j : ℕ) :
    Measurable (fun w => taggedEveSideIndex enum (f w) (g w) (e w) (a w) j) :=
  measurable_matchSideTime enum
    (fun l => (measurable_taggedIntervalRank l.1 l.2).comp (hf.prodMk hg))
    ((measurable_coe_nnreal_ennreal.comp ha).add ((measurable_eveRank_dloc j).1.comp he)) j

/-- On a tagged realization, every realized restarted Eve rank is assigned
to its actual side family and carries its actual jump size. -/
theorem taggedEveSideIndex_readback {α x q : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0) (hq : 0 ≤ q)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : leafBirthTime α x y ζ ℓ = ⊤)
    (hpow : ∀ k, jumpPowerSum (cell α x y ζ (leafAncestor ℓ k)) q ⊤ ≠ ⊤)
    {f e : BGW.Skorokhod.DLoc} {a s : ℝ≥0} {j : ℕ}
    (hf : f.1 = fun t => (taggedPath α x y ζ ℓ t).1)
    (he : ∀ t, f.1 (a + t) = e.1 t) (hj : IsEveRank e.1 j s)
    {enum : ℕ → ℕ × ℕ} (henum : Function.Surjective enum) :
    ∃ l : ℕ × ℕ, taggedEveSideIndex enum f (taggedPath α x y ζ ℓ) e a j = Sum.inl l ∧
      labelBirthTime α x y ζ ℓ l.1 l.2 = (a + s : ℝ≥0) ∧
      labelJumpSize α x y ζ ℓ l.1 l.2 = eveDaughterSize e.1 j := by
  have hc : IsCadlag (fun t => (taggedPath α x y ζ ℓ t).1) := hf ▸ f.2
  have hrestart : ∀ t, (taggedPath α x y ζ ℓ (a + t)).1 = e.1 t :=
    fun t => (congrFun hf (a + t)).symm.trans (he t)
  obtain ⟨l, ⟨ht, hz⟩, _⟩ :=
    existsUnique_label_of_restartedEveRank hy hy₀ hq hfin hlife hpow hc e.2 hrestart hj
  refine ⟨l, ?_, ht, hz⟩
  have hread (i : ℕ × ℕ) :
      taggedIntervalRank f (taggedPath α x y ζ ℓ) i.1 i.2 = labelBirthTime α x y ζ ℓ i.1 i.2 :=
    (taggedIntervalRank_readback hy hy₀ hq hfin (hpow i.1) f hf).1
  unfold taggedEveSideIndex
  rw [eveJumpTime_of_rank hj, ← ENNReal.coe_add]
  apply matchSideTime_eq_inl henum ((hread l).trans ht) ENNReal.coe_ne_top
  intro i hi
  exact labelBirthTime_inj_of_finite hfin ((hread i).symm.trans (hi.trans ht.symm))
    (((hread i).symm.trans hi).trans_ne ENNReal.coe_ne_top)

end GrowthFragmentationMartingales.N28
