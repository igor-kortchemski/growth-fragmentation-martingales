/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitMother
public import GrowthFragmentationMartingales.Proofs.T68R.CellStop
public import GrowthFragmentationMartingales.Proofs.T68R.MotherSplitRestart
public import GrowthFragmentationMartingales.Proofs.T68R.BranchActivation

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open N5 N6 N21

/-- On the first retained split, the actual chronological binary
readout is the join of the stopped parent and the two subtrees
selected by the switch law. -/
theorem cellBinaryReadout_eq_originalSwitchTrees
    (A D₀ : DrivingArray) (i : JumpCutIndex) {α x b p : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hp : 0 ≤ p) :
    let ξ (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let d := A []
    let H := jumpCutHistory i d.1
    let τ := switchAge α x H
    let g := cell α x ξ ζ []
    let C := originalSwitchTrees α hx D₀ i d (fun j u => A (u ++ [j]))
    let P (t : ℝ≥0) := if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0
    let G (bit : Bool) :=
      if bit then cellBinaryReadout α (switchBirthSize α hx H) b
        (fun u => (C.2.1 u).1.1) (fun u => (C.2.1 u).2)
      else cellBinaryReadout α (switchMass x H) b
        (fun u => (C.1 u).1.1) (fun u => (C.1 u).2)
    jumpCut i d.1.1 < d.2 → jumpPowerSum g p ⊤ ≠ ⊤ →
    IsCadlag g → (∀ j : ℕ, ξ [j] 0 = 0) → (∀ j : ℕ, 0 < ζ [j]) →
    (∀ t, (retainedBirths α x b ξ ζ t).Finite) →
    WatchRetainedSplit b b g τ → (∀ s < τ, ¬ WatchRetainedSplit b b g s) →
    ∀ t a, cellBinaryReadout α x b ξ ζ t a =
      match a with | [] => P t | bit :: v => fromBirthPath τ (G bit) t v := by
  classical
  intro ξ ζ d H τ g C P G hl hpow hg hzero hlife hfin hsplit hfirst t a
  have hc (j : ℕ) : IsCadlag (ξ [j]) := (A [j]).1.2
  cases a with
  | nil => exact cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hg hc hzero hlife (hfin t)
  | cons bit a =>
    change _ = fromBirthPath τ (G bit) t a
    by_cases hpre : t < τ
    · rw [fromBirthPath, ite_eq_right hpre.not_ge, Pi.zero_apply]
      exact cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb hp hpow hc hzero hlife
        (fun r hr => hfirst r (hr.trans_lt hpre)) (List.cons_ne_nil bit a)
    · have hpost := le_of_not_gt hpre
      let s := t - τ
      have ht : τ + s = t := add_tsub_cancel_of_le hpost
      obtain ⟨j, l, hw, hj⟩ := retainedBirthHistory_first_watchRetainedSplit
        hpost hb hp hpow hc hzero hlife (hfin t) hsplit hfirst
      have hj' : negJumpTime (motherPath α x d) j = (τ : ℝ≥0∞) := by
        simpa only [birthTime, zero_add, g, cell, ξ, ζ, d, motherPath] using hj
      let R := jumpRestart i d
      let before := (switchPrefix α hx H).1
      let after := motherPath α (switchMass x H) R
      let D (j : ℕ) (u : Ulam) := A (u ++ [j])
      have hmass : g τ = switchMass x H := motherPath_switchAge hx i d hl
      have hpos : 0 < g τ := hb.trans (hsplit.2 τ le_rfl)
      have hR : motherRestartDriver α x τ d = R := motherRestartDriver_eq_jumpRestart hx i d
      have hafter : restartedMother α x τ d = after := by
        unfold restartedMother
        change motherPath α (g τ) (motherRestartDriver α x τ d) = _
        rw [hmass, hR]
      have hcover (k : ℕ) (hk : (τ : ℝ≥0∞) < negJumpTime g k) (hk' : negJumpTime g k ≠ ⊤) :
          ∃ j, negJumpTime after j ≠ ⊤ ∧ futureRank α x τ d j = k := by
        obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks hx hp d hpos hpow
        obtain ⟨v, hv⟩ := negJumpTime_ne_top_iff.mp hk'
        have hv' : τ < v := by simpa only [negJumpTime_of_rank hv, ENNReal.coe_lt_coe] using hk
        let j := e.symm ⟨k, v, hv', hv⟩
        have hreal : negJumpTime (restartedMother α x τ d) j.val ≠ ⊤ :=
          negJumpTime_ne_top_iff.mpr j.property
        have hjk : (e j).val = k := congrArg Subtype.val (e.apply_symm_apply _)
        have hmatch := futureRank_selected_of_realized hx hp d hpos hpow hreal
        refine ⟨j.val, hafter ▸ hreal, rank_eq_of_time_eq (f := motherPath α x d) ?_ ?_⟩
        · rw [futureRank_spec hmatch.1]
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hreal⟩
        · rw [futureRank_spec hmatch.1, ← (he j).1, hjk]
      rw [fromBirthPath, ite_eq_left hpost]
      cases bit with
      | false =>
        let Y (u : Ulam) := (C.1 u).1.1
        let L (u : Ulam) := (C.1 u).2
        have hroot : C.1 [] = R := by simp [C, originalSwitchTrees, switchTrees, R]
        have hcell : cell α (g τ) Y L [] = after := by
          simp only [cell, Y, L, hroot, hmass, after, motherPath]
        have hcut : (N5.clockScale α x * τ : ℝ≥0∞) < lampertiTotal α (ξ []) (ζ []) :=
          (cellProcess_pos_iff (A []).1.2 hx τ).mp hpos
        have hclock :
            (clockCut (-α) (N5.clockScale α x * τ) (ξ [])).toNNReal =
              LampertiPath.inverseClock (-α) (ξ []) (N5.clockScale α x * τ) := by
          rw [clockCut, ite_eq_left (inverseClock_lt_lifetime (A []).1.2 hcut), ENNReal.toNNReal_coe]
        have hY : Y [] = TailAtomless.futurePath (ξ [])
            (LampertiPath.inverseClock (-α) (ξ []) (N5.clockScale α x * τ)) := by
          change (C.1 []).1.1 = _
          rw [hroot, ← hR, motherRestartDriver]
          change TailAtomless.futurePath (ξ []) _ = _
          rw [hclock]
        have hL : L [] = ζ [] - (LampertiPath.inverseClock (-α) (ξ []) (N5.clockScale α x * τ) : ℝ≥0) := by
          change (C.1 []).2 = _
          rw [hroot, ← hR, motherRestartDriver]
          change ζ [] - ((clockCut (-α) (N5.clockScale α x * τ) (ξ [])).toNNReal : ℝ≥0∞) = _
          rw [hclock]
        rw [← ht] at hw
        have hread := cellBinaryReadout_at_first_split_mother (y := ξ) (ζ := ζ)
          (Y := Y) (L := L) (A []).1.2 hx hpos hsplit.2 hY hL
          (ht.symm ▸ hfin t) hw hj (futureRank α x τ d)
        have hmatch (k : ℕ) (hk : negJumpTime (cell α (g τ) Y L []) k ≠ ⊤) :
            (∀ u, Y (u ++ [k]) = ξ (u ++ [futureRank α x τ d k])) ∧
              (∀ u, L (u ++ [k]) = ζ (u ++ [futureRank α x τ d k])) ∧
              negJumpSize (cell α (g τ) Y L []) k = negJumpSize g (futureRank α x τ d k) ∧
              negJumpTime g (futureRank α x τ d k) =
                (τ : ℝ≥0∞) + negJumpTime (cell α (g τ) Y L []) k := by
          have hk' : negJumpTime (restartedMother α x τ d) k ≠ ⊤ := (hcell.trans hafter.symm) ▸ hk
          have hrow (u : Ulam) :
              C.1 (u ++ [k]) = A (u ++ [futureRank α x τ d k]) := by
            simp only [C, originalSwitchTrees, switchTrees, assembleDrivers_append]
            change (selectSwitchRows D₀ τ before after (negJumpTime g) D (.late k)) u = _
            rw [← hafter]
            exact congrFun (selectSwitchRows_late D₀ D hx hp d before hpos hpow hk') u
          obtain ⟨hsel, hsz⟩ := futureRank_selected_of_realized hx hp d hpos hpow hk'
          refine ⟨fun u => congrArg (fun z : KilledDriver => z.1.1) (hrow u),
            fun u => congrArg Prod.snd (hrow u), ?_, ?_⟩
          · rw [hcell, ← hafter]
            exact hsz.symm
          · rw [hcell, ← hafter]
            exact futureRank_spec hsel
        have hEq := hread hmatch (fun k h hk => by
          change ∃ i, negJumpTime (cell α (g τ) Y L []) i ≠ ⊤ ∧ futureRank α x τ d i = k
          rw [hcell]
          exact hcover k h hk) a
        simpa only [ht, G, Bool.false_eq_true, ite_false, show cell α x ξ ζ [] τ = switchMass x H from hmass, s, Y, L] using hEq
      | true =>
        have hchild : C.2.1 = D j := selectSwitchRows_tagged D₀ D (motherPath α x d) before after hj'
        have hsz : switchBirthSize α hx H = initialSize α x ξ ζ [j] :=
          switchBirthSize_eq_negJumpSize hx i d hl hj'
        have ht' : (birthTime α x ξ ζ [j]).toNNReal = τ := by rw [hj, ENNReal.toNNReal_coe]
        have hread := cellBinaryReadout_at_first_split_daughter
          (α := α) (x := x) (b := b) (y := ξ) (ζ := ζ) (s := s) (j := j) (l := l)
        dsimp only at hread
        rw [ht', ht] at hread
        simpa only [G, ite_true, hchild, hsz, D, ξ, ζ] using hread (hfin t) hw a

/-- The restarted unit-mass observations give the actual chronological
cell readout in the parent's clock and mass units. -/
theorem cellBinaryReadout_eq_scaled_originalSwitchTrees
    (A D₀ : DrivingArray) (i : JumpCutIndex) {α x b p : ℝ} {speed : ℝ≥0}
    (hx : 0 < x) (hb : 0 < b) (hp : 0 ≤ p) (hv : 0 < speed) :
    let ξ (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let d := A []
    let H := jumpCutHistory i d.1
    let τ := switchAge α x H
    let g := cell α x ξ ζ []
    let C := originalSwitchTrees α hx D₀ i d (fun j u => A (u ++ [j]))
    let P (t : ℝ≥0) :=
      if ((speed * t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b g then g (speed * t) else 0
    let mass (bit : Bool) := if bit then switchBirthSize α hx H else switchMass x H
    let B (bit : Bool) := if bit then C.2.1 else C.1
    let G (bit : Bool) (t : ℝ≥0) (a : List Bool) :=
      mass bit * cellBinaryReadout α 1 (b / mass bit)
        (fun u => (B bit u).1.1) (fun u => (B bit u).2)
        (speed * ((mass bit ^ α).toNNReal * t)) a
    jumpCut i d.1.1 < d.2 → jumpPowerSum g p ⊤ ≠ ⊤ →
    IsCadlag g → (∀ j : ℕ, ξ [j] 0 = 0) → (∀ j : ℕ, 0 < ζ [j]) →
    (∀ t, (retainedBirths α x b ξ ζ t).Finite) →
    WatchRetainedSplit b b g τ → (∀ s < τ, ¬ WatchRetainedSplit b b g s) →
    (∀ bit t, (retainedBirths α 1 (b / mass bit)
      (fun u => (B bit u).1.1) (fun u => (B bit u).2) t).Finite) →
    ∀ t a, cellBinaryReadout α x b ξ ζ (speed * t) a =
      match a with | [] => P t | bit :: v => fromBirthPath (τ / speed) (G bit) t v := by
  classical
  intro ξ ζ d H τ g C P mass B G hl hpow hg hzero hlife hfin hsplit hfirst hB t a
  have Hread := cellBinaryReadout_eq_originalSwitchTrees A D₀ i hx hb hp
    hl hpow hg hzero hlife hfin hsplit hfirst (speed * t) a
  cases a with
  | nil => exact Hread
  | cons bit a =>
    let U (s : ℝ≥0) := cellBinaryReadout α (mass bit) b
      (fun u => (B bit u).1.1) (fun u => (B bit u).2) s
    have Hread' : cellBinaryReadout α x b ξ ζ (speed * t) (bit :: a) =
        fromBirthPath τ U (speed * t) a := by
      cases bit <;> simpa only [U, B, mass, ite_true, Bool.false_eq_true, ite_false] using Hread
    rw [Hread']
    have hv' : (0 : ℝ≥0) < speed := hv
    have hdate : τ / speed ≤ t ↔ τ ≤ speed * t := by
      rw [div_le_iff₀ hv', mul_comm t speed]
    change fromBirthPath τ U (speed * t) a = fromBirthPath (τ / speed) (G bit) t a
    by_cases h : τ / speed ≤ t
    · rw [fromBirthPath, ite_eq_left (hdate.mp h), fromBirthPath, ite_eq_left h]
      have hmass : 0 < mass bit := by
        cases bit
        · change 0 < switchMass x H
          exact mul_pos hx (Real.exp_pos _)
        · change 0 < switchBirthSize α hx H
          rw [switchBirthSize_jumpCutHistory hx i d hl]
          change 0 < negJump g τ
          rw [negJump, ite_eq_left ⟨hb.trans (hsplit.2 τ le_rfl), sub_pos.mp (hb.trans hsplit.1)⟩]
          exact hb.trans hsplit.1
      have htau : speed * (t - τ / speed) = speed * t - τ := by
        rw [mul_tsub, mul_comm speed (τ / speed), div_mul_cancel₀ _ hv.ne']
      have hs := cellBinaryReadout_scale α 1 b hmass
        (fun u => (B bit u).1.1) (fun u => (B bit u).2) (speed * t - τ) (hB bit _) a
      change U (speed * t - τ) a =
        mass bit * cellBinaryReadout α 1 (b / mass bit)
          (fun u => (B bit u).1.1) (fun u => (B bit u).2)
          (speed * ((mass bit ^ α).toNNReal * (t - τ / speed))) a
      rw [mul_left_comm speed, htau]
      simpa only [U, mul_one] using hs
    · rw [fromBirthPath, ite_eq_right (hdate.not.mp h), fromBirthPath, ite_eq_right h]

end GrowthFragmentationMartingales.T68R
