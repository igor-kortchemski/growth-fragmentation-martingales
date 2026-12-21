/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EveSubtree
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks

/-!
# The discounted ranking of the jumps of the Eve path

The daughters of the Eve cell with path `e` are born at the negative jumps of `e`, ranked by the
discounted sizes `e^{-s} |Δ₋ e(s)|` (`eveJumpTime`). A rank is carried by at most one time
(`isEveRank_unique`), so distinct daughters are born at distinct jumps and
`∑_{b_j ≤ t} z_j^q ≤ ∑_{0 < s ≤ t} |Δ₋ e(s)|^q` (`tsum_eveDaughter_le_jumpPowerSum`).
On càdlàg paths the ranked times and sizes are measurable (`measurable_eveRank_dloc`), by the
countable cover of jump times used for the ordinary ranking.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec jumpSize finite_setOf_jump_gt_cadlag)

namespace GrowthFragmentationMartingales.N28

open N6 N20

/-- The jumps of `e` ahead of the time `t` in the discounted ranking. -/
def eveAhead (e : Path) (t : ℝ≥0) : Set ℝ≥0 :=
  {s | discountedJump e t < discountedJump e s ∨
    (discountedJump e s = discountedJump e t ∧ t < s)}

/-- `t` carries the rank `j` in the discounted ranking of the jumps of `e`. -/
def IsEveRank (e : Path) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < discountedJump e t ∧ (eveAhead e t).encard = j

theorem discountedJump_pos_iff (e : Path) (t : ℝ≥0) :
    0 < discountedJump e t ↔ 0 < negJump e t :=
  mul_pos_iff_of_pos_left (Real.exp_pos _)

private theorem ahead_false {e : Path} {j : ℕ} {a b : ℝ≥0} (ha : IsEveRank e j a)
    (hb : IsEveRank e j b) (hab : b ∈ eveAhead e a) : False := by
  have hsub : eveAhead e b ⊆ eveAhead e a := by
    intro s hs
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hs with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (lt_of_lt_of_eq h1 h3.symm)
    · exact Or.inl (lt_of_eq_of_lt h1.symm h3)
    · exact Or.inr ⟨h3.trans h1, h2.trans h4⟩
  have hnot : b ∉ eveAhead e b := by simp [eveAhead]
  have hss : eveAhead e b ⊂ eveAhead e a := (Set.ssubset_iff_of_subset hsub).mpr ⟨b, hab, hnot⟩
  have hfin : (eveAhead e b).Finite := Set.finite_of_encard_eq_coe hb.2
  have hlt := hfin.encard_lt_encard hss
  rw [hb.2, ha.2] at hlt
  exact lt_irrefl _ hlt

/-- A rank of the discounted ranking is carried by at most one time. -/
theorem isEveRank_unique {e : Path} {j : ℕ} {t t' : ℝ≥0} (h : IsEveRank e j t)
    (h' : IsEveRank e j t') : t = t' := by
  by_contra hne
  rcases lt_trichotomy (discountedJump e t) (discountedJump e t') with h1 | h1 | h1
  · exact ahead_false h h' (Or.inl h1)
  · rcases lt_or_gt_of_ne hne with h2 | h2
    · exact ahead_false h h' (Or.inr ⟨h1.symm, h2⟩)
    · exact ahead_false h' h (Or.inr ⟨h1, h2⟩)
  · exact ahead_false h' h (Or.inl h1)

theorem eveJumpTime_of_rank {e : Path} {j : ℕ} {t : ℝ≥0} (h : IsEveRank e j t) :
    eveJumpTime e j = t := by
  apply le_antisymm
  · exact iInf₂_le (f := fun (t : ℝ≥0) (_ : IsEveRank e j t) => (t : ℝ≥0∞)) t h
  · exact le_iInf₂ (f := fun (t : ℝ≥0) (_ : IsEveRank e j t) => (t : ℝ≥0∞))
      fun t' h' => by rw [isEveRank_unique h h']

theorem eveJumpTime_ne_top_iff {e : Path} {j : ℕ} :
    eveJumpTime e j ≠ ⊤ ↔ ∃ t, IsEveRank e j t := by
  constructor
  · intro h
    by_contra hn
    exact h (top_unique (le_iInf₂ (f := fun (t : ℝ≥0) (_ : IsEveRank e j t) => (t : ℝ≥0∞))
      fun s hs => (hn ⟨s, hs⟩).elim))
  · rintro ⟨s, hs⟩
    rw [eveJumpTime_of_rank hs]
    exact ENNReal.coe_ne_top

theorem eveDaughterSize_of_rank {e : Path} {j : ℕ} {t : ℝ≥0} (h : IsEveRank e j t) :
    eveDaughterSize e j = negJump e t := by
  simp [eveDaughterSize, eveJumpTime_of_rank h]

theorem eveDaughterSize_of_not_rank {e : Path} {j : ℕ} (h : ¬ ∃ t, IsEveRank e j t) :
    eveDaughterSize e j = 0 := by
  have ht : eveJumpTime e j = ⊤ := by
    by_contra hne
    exact h (eveJumpTime_ne_top_iff.mp hne)
  simp [eveDaughterSize, ht]

/-- The daughter weights of the Eve cell born by time `t` are bounded by the jump power sum of
the Eve path. -/
theorem tsum_eveDaughter_le_jumpPowerSum (e : Path) (q : ℝ) (t : ℝ≥0) :
    (∑' j, if eveJumpTime e j ≤ t then birthWeight q (eveDaughterSize e j) else 0) ≤
      jumpPowerSum e q t := by
  classical
  let A := {j : ℕ | ∃ s, IsEveRank e j s}
  let τ (j : A) : ℝ≥0 := Classical.choose j.2
  have hτ (j : A) : IsEveRank e j (τ j) := Classical.choose_spec j.2
  have hinj : Function.Injective τ := by
    intro i k hik
    apply Subtype.ext
    have h1 := (hτ i).2
    have h2 := (hτ k).2
    rw [hik] at h1
    exact_mod_cast h1.symm.trans h2
  let F (j : ℕ) : ℝ≥0∞ := if eveJumpTime e j ≤ t then birthWeight q (eveDaughterSize e j) else 0
  let g (s : ℝ≥0) : ℝ≥0∞ :=
    if 0 < s ∧ (s : ℝ≥0∞) ≤ (t : ℝ≥0∞) ∧ 0 < negJump e s then ENNReal.ofReal (negJump e s ^ q)
    else 0
  have hsupp : Function.support F ⊆ A := by
    intro j hj
    by_contra hA
    apply hj
    simp [F, eveDaughterSize_of_not_rank hA, birthWeight]
  have hle (j : A) : F j ≤ g (τ j) := by
    have hr := hτ j
    have hpos : 0 < negJump e (τ j) := (discountedJump_pos_iff e _).mp hr.1
    have hτpos : 0 < τ j := by
      apply pos_of_ne_zero
      intro h0
      rw [h0, negJump_zero] at hpos
      exact lt_irrefl _ hpos
    simp only [F, g, eveJumpTime_of_rank hr, eveDaughterSize_of_rank hr]
    by_cases hb : ((τ j : ℝ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞)
    · simp [hb, hτpos, hpos, birthWeight]
    · simp [hb]
  calc
    (∑' j, F j) = ∑' j : A, F j := (tsum_subtype_eq_of_support_subset hsupp).symm
    _ ≤ ∑' j : A, g (τ j) := ENNReal.tsum_le_tsum hle
    _ ≤ ∑' s, g s := ENNReal.tsum_comp_le_tsum_of_injective hinj g
    _ = jumpPowerSum e q t := rfl

/-! ## Measurability of the discounted ranking -/

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Path} {b : Ω → ℕ → ℝ≥0}

private def firstOcc (b : Ω → ℕ → ℝ≥0) (w : Ω) (n : ℕ) : Prop :=
  ∀ k : Fin n, b w k ≠ b w n

private def aheadIdx (X : Ω → Path) (b : Ω → ℕ → ℝ≥0) (w : Ω) (n k : ℕ) : Prop :=
  firstOcc b w k ∧
    (discountedJump (X w) (b w n) < discountedJump (X w) (b w k) ∨
      (discountedJump (X w) (b w k) = discountedJump (X w) (b w n) ∧ b w n < b w k))

omit [MeasurableSpace Ω] in
private theorem count_aheadIdx (w : Ω) (n : ℕ) (hn : 0 < discountedJump (X w) (b w n))
    (hcover : ∀ s, 0 < discountedJump (X w) s → ∃ k, b w k = s) :
    {k | aheadIdx X b w n k}.encard = (eveAhead (X w) (b w n)).encard := by
  classical
  let S := {k | aheadIdx X b w n k}
  have hinj : InjOn (b w) S := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.1 ⟨i, h⟩ hij).elim
    · exact h
    · exact (hi.1 ⟨j, h⟩ hij.symm).elim
  have he : b w '' S = eveAhead (X w) (b w n) := by
    ext s
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk.2
    · intro hs
      have hp : 0 < discountedJump (X w) s :=
        hs.elim (fun h => hn.trans h) (fun h => h.1.symm ▸ hn)
      let k := Nat.find (hcover s hp)
      have hk : b w k = s := Nat.find_spec (hcover s hp)
      refine ⟨k, ⟨?_, ?_⟩, hk⟩
      · intro i hi
        exact Nat.find_min (hcover s hp) i.2 (hi.trans hk)
      · rw [hk]
        exact hs
  change S.encard = _
  rw [← he, hinj.encard_image]

private theorem measurableSet_eveRank (hb : ∀ n, Measurable (fun w => b w n))
    (hm : ∀ n, Measurable (fun w => discountedJump (X w) (b w n)))
    (hcover : ∀ w s, 0 < discountedJump (X w) s → ∃ n, b w n = s) (j n : ℕ) :
    MeasurableSet {w | IsEveRank (X w) j (b w n)} := by
  classical
  let N (w : Ω) := ∑' k : ℕ, if aheadIdx X b w n k then (1 : ℝ≥0∞) else 0
  have hN : Measurable N := by
    apply Measurable.tsum
    intro k
    refine measurable_const.ite ?_ measurable_const
    have hfirst : MeasurableSet {w | firstOcc b w k} := by
      rw [show {w | firstOcc b w k} = ⋂ i : Fin k, {w | b w i = b w k}ᶜ by
        ext w
        simp [firstOcc]]
      exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (hb i) (hb k)).compl
    have hlt : MeasurableSet {w | b w n < b w k} := measurableSet_lt (hb n) (hb k)
    exact hfirst.inter ((measurableSet_lt (hm n) (hm k)).union
      ((measurableSet_eq_fun (hm k) (hm n)).inter hlt))
  have he : {w | IsEveRank (X w) j (b w n)} =
      {w | 0 < discountedJump (X w) (b w n)} ∩ {w | N w = (j : ℝ≥0∞)} := by
    ext w
    change (_ ∧ _) ↔ _ ∧ _
    apply and_congr_right
    intro hp
    have hc : N w = ({k : ℕ | aheadIdx X b w n k}.encard : ℝ≥0∞) := by
      rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : ℕ => (1 : ℝ≥0∞))]
      rfl
    change _ = _ ↔ N w = _
    rw [hc, count_aheadIdx w n hp (hcover w)]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [he]
  exact (measurableSet_lt measurable_const (hm n)).inter (measurableSet_eq_fun hN measurable_const)

/-- Measurability of the discounted ranking from a countable measurable cover of the jump
times. -/
theorem measurable_eveRank_of_cover
    (hb : ∀ n, Measurable (fun w => b w n))
    (hmN : ∀ n, Measurable (fun w => negJump (X w) (b w n)))
    (hcover : ∀ w s, 0 < negJump (X w) s → ∃ n, b w n = s) (j : ℕ) :
    Measurable (fun w => eveJumpTime (X w) j) ∧
      Measurable (fun w => eveDaughterSize (X w) j) := by
  classical
  have hm (n : ℕ) : Measurable (fun w => discountedJump (X w) (b w n)) :=
    ((measurable_coe_nnreal_real.comp (hb n)).neg.exp).mul (hmN n)
  have hcover' : ∀ w s, 0 < discountedJump (X w) s → ∃ n, b w n = s :=
    fun w s hs => hcover w s ((discountedJump_pos_iff _ _).mp hs)
  let C (n : ℕ) := {w | IsEveRank (X w) j (b w n)}
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_eveRank hb hm hcover' j n
  let T (w : Ω) := ⨅ n, if w ∈ C n then (b w n : ℝ≥0∞) else ⊤
  let V (w : Ω) := ⨆ n, if w ∈ C n then ENNReal.ofReal (negJump (X w) (b w n)) else 0
  have hT : Measurable T := Measurable.iInf fun n =>
    (measurable_coe_nnreal_ennreal.comp (hb n)).ite (hC n) measurable_const
  have hV : Measurable V := Measurable.iSup fun n =>
    (hmN n).ennreal_ofReal.ite (hC n) measurable_const
  have he (w : Ω) : eveJumpTime (X w) j = T w ∧ eveDaughterSize (X w) j = (V w).toReal := by
    by_cases hw : ∃ s, IsEveRank (X w) j s
    · obtain ⟨s, hs⟩ := hw
      obtain ⟨n, hn⟩ := hcover' w s hs.1
      have hn' : w ∈ C n := by
        change IsEveRank _ _ (b w n)
        rwa [hn]
      have hpos : 0 < negJump (X w) s := (discountedJump_pos_iff _ _).mp hs.1
      constructor
      · rw [eveJumpTime_of_rank hs]
        apply le_antisymm
        · apply le_iInf
          intro k
          by_cases hk : w ∈ C k
          · rw [ite_eq_left hk, isEveRank_unique hs hk]
          · rw [ite_eq_right hk]
            exact le_top
        · exact iInf_le_of_le n (by rw [ite_eq_left hn', hn])
      · rw [eveDaughterSize_of_rank hs, show V w = ENNReal.ofReal (negJump (X w) s) by
          apply le_antisymm
          · apply iSup_le
            intro k
            by_cases hk : w ∈ C k
            · rw [ite_eq_left hk, isEveRank_unique hs hk]
            · rw [ite_eq_right hk]
              exact zero_le
          · exact le_iSup_of_le n (by rw [ite_eq_left hn', hn])]
        exact (ENNReal.toReal_ofReal hpos.le).symm
    · have hnot (n : ℕ) : w ∉ C n := fun h => hw ⟨b w n, h⟩
      have ht : eveJumpTime (X w) j = ⊤ := by
        by_contra hne
        exact hw (eveJumpTime_ne_top_iff.mp hne)
      exact ⟨by simp [ht, T, hnot], by simp [eveDaughterSize_of_not_rank hw, V, hnot]⟩
  constructor
  · rw [show (fun w => eveJumpTime (X w) j) = T from funext fun w => (he w).1]
    exact hT
  · rw [show (fun w => eveDaughterSize (X w) j) = fun w => (V w).toReal from
      funext fun w => (he w).2]
    exact hV.ennreal_toReal

/-- The discounted ranking of a càdlàg path is measurable in the path. -/
theorem measurable_eveRank_dloc (j : ℕ) :
    Measurable (fun f : DLoc => eveJumpTime f.1 j) ∧
      Measurable (fun f : DLoc => eveDaughterSize f.1 j) := by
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
  refine measurable_eveRank_of_cover (X := fun f : DLoc => f.1) hb hm (fun f s hs => ?_) j
  have hs0 : 0 < s := by
    apply pos_of_ne_zero
    rintro rfl
    simp at hs
  have hd : f.1 s ≠ Function.leftLim f.1 s := by
    intro he
    simp [negJump, he] at hs
  obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 f s hs0 hd
  exact ⟨n, by simp only [b, hn, WithTop.untopD_coe]⟩

/-- Discounted jump sizes that vanish at infinity give a finite rank to
every negative Eve jump. Local finiteness follows from càdlàg regularity. -/
theorem exists_eveRank_of_discountedJump_tendsto_zero {e : Path} (he : IsCadlag e)
    (ht : Tendsto (discountedJump e) atTop (𝓝 0)) {s : ℝ≥0} (hs : 0 < negJump e s) :
    ∃! j : ℕ, IsEveRank e j s := by
  let v := discountedJump e s
  have hv : 0 < v := (discountedJump_pos_iff e s).mpr hs
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds hv))
  have hs₀ : (eveAhead e s).Finite := by
    refine (finite_setOf_jump_gt_cadlag he (half_pos hv) B).subset ?_
    intro r hr
    have hvr : v ≤ discountedJump e r := hr.elim le_of_lt (fun hh => hh.1.ge)
    have hrB : r < B := lt_of_not_ge (fun hb => (hB r hb).not_ge hvr)
    have hp : 0 < negJump e r := (discountedJump_pos_iff e r).mp (hv.trans_le hvr)
    have hdr : discountedJump e r ≤ negJump e r := by
      unfold discountedJump
      exact mul_le_of_le_one_left hp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg))
    have hj : negJump e r = jumpSize e r := by
      unfold negJump at hp ⊢
      split_ifs at hp with h
      · rw [ite_eq_left h, jumpSize, abs_of_nonpos (sub_nonpos.mpr h.2.le), neg_sub]
      · exact (lt_irrefl _ hp).elim
    exact ⟨hrB.le, (half_lt_self hv).trans_le (hvr.trans (hdr.trans_eq hj))⟩
  obtain ⟨j, hj⟩ := hs₀.exists_encard_eq_coe
  exact ⟨j, ⟨hv, hj⟩, fun k hk => Nat.cast_inj.mp (hk.2.symm.trans hj)⟩

end GrowthFragmentationMartingales.N28
