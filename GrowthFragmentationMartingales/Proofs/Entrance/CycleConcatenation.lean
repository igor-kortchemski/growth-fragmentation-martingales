/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.PathGluing

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace GrowthFragmentationMartingales.N17

/-- Prepend a path before the restart time, retaining the right-hand value
from the restarted path at the joint. -/
@[expose] noncomputable def prependCycle (a : ℝ≥0) (p q : Path) : Path :=
  fun t => if t < a then p t else q t

theorem isCadlag_prependCycle {p q : Path} (hp : IsCadlag p) (hq : IsCadlag q)
    (a : ℝ≥0) : IsCadlag (prependCycle a p q) := by
  refine ⟨?_, ?_⟩
  · intro t
    change Tendsto (prependCycle a p q) (𝓝[>] t) (𝓝 (prependCycle a p q t))
    by_cases ht : t < a
    · rw [prependCycle, ite_eq_left ht]
      apply (hp.isRightContinuous t).tendsto.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
      exact (ite_eq_left (show s < a from hs)).symm
    · rw [prependCycle, ite_eq_right ht]
      apply (hq.isRightContinuous t).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
      exact (ite_eq_right (not_lt_of_ge ((le_of_not_gt ht).trans (show t < s from hs).le))).symm
  · intro t
    by_cases ht : t ≤ a
    · obtain ⟨l, hl⟩ := hp.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
      exact (ite_eq_left ((show s < t from hs).trans_le ht)).symm
    · obtain ⟨l, hl⟩ := hq.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with s hs
      exact (ite_eq_right (not_lt_of_ge (show a < s from hs).le)).symm

/-- Join finitely many past segments to the future at the reference cut.
Segment `n + 1` is used strictly before `τ n` until an earlier segment is prepended. -/
@[expose] noncomputable def cycleTails (τ : ℕ → ℝ≥0) (p : ℕ → Path) : ℕ → Path
  | 0 => p 0
  | n + 1 => prependCycle (τ n) (p (n + 1)) (cycleTails τ p n)

theorem isCadlag_cycleTails {τ : ℕ → ℝ≥0} {p : ℕ → Path} (hp : ∀ n, IsCadlag (p n)) :
    ∀ n, IsCadlag (cycleTails τ p n)
  | 0 => hp 0
  | n + 1 => isCadlag_prependCycle (hp (n + 1)) (isCadlag_cycleTails hp n) _

/-- Adding earlier cycles leaves the tail after a given cut unchanged. -/
theorem cycleTails_eq_of_le {τ : ℕ → ℝ≥0} {p : ℕ → Path} (hτ : Antitone τ)
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ≥0} (ht : τ m ≤ t) :
    cycleTails τ p n t = cycleTails τ p m t := by
  induction n with
  | zero => have hm : m = 0 := by omega
            rw [hm]
  | succ n ih =>
    rcases lt_or_eq_of_le hmn with h | rfl
    · rw [cycleTails, prependCycle, ite_eq_right
        (not_lt_of_ge ((hτ (Nat.lt_succ_iff.mp h)).trans ht))]
      exact ih (Nat.lt_succ_iff.mp h)
    · rfl

theorem measurable_cycleTails {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → ℕ → ℝ≥0} {p : Ω → ℕ → Path} (hτ : ∀ n, Measurable fun w => τ w n)
    (hp : ∀ n t, Measurable fun w => p w n t) (t : ℝ≥0) :
    ∀ n, Measurable (fun w => cycleTails (τ w) (p w) n t)
  | 0 => hp 0 t
  | n + 1 => (hp (n + 1) t).ite (measurableSet_lt measurable_const (hτ n))
      (measurable_cycleTails hτ hp t n)

/-- Concatenation of backwards cycle segments with a future tail. The cuts
accumulate at zero, where the path is defined to be zero. -/
@[expose] noncomputable def concatenateEntrance (τ : ℕ → ℝ≥0) (p : ℕ → Path)
    (hτ : Tendsto τ atTop (𝓝 0)) : Path :=
  glueEntrance τ (cycleTails τ p) hτ

/-- The concatenated entrance path is càdlàg if the absolute size on the past
segments is uniformly small sufficiently far in the past. -/
theorem isCadlag_concatenateEntrance {τ : ℕ → ℝ≥0} {p : ℕ → Path}
    (hmono : StrictAnti τ) (hτ : Tendsto τ atTop (𝓝 0))
    (hp : ∀ n, IsCadlag (p n))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ n ≥ N, ∀ t, τ (n + 1) ≤ t → t < τ n → |p (n + 1) t| < ε) :
    IsCadlag (concatenateEntrance τ p hτ) := by
  apply isCadlag_glueEntrance hτ (isCadlag_cycleTails hp)
  · intro n m t hn hm
    rcases le_total n m with h | h
    · exact (cycleTails_eq_of_le hmono.antitone h hn.le).symm
    · exact cycleTails_eq_of_le hmono.antitone h hm.le
  · intro ε hε
    obtain ⟨N, hN⟩ := hsmall ε hε
    refine ⟨τ N, (show 0 ≤ τ (N + 1) from zero_le).trans_lt (hmono (Nat.lt_succ_self N)), ?_⟩
    intro n t hnt ht
    induction n with
    | zero => exact ((hnt.trans ht).not_ge (hmono.antitone (Nat.zero_le N))).elim
    | succ n ih =>
      by_cases h : t < τ n
      · rw [cycleTails, prependCycle, ite_eq_left h]
        have hn : N ≤ n := by
          by_contra! hlt
          exact (ht.trans_le (hmono.antitone (Nat.succ_le_of_lt hlt))).not_ge hnt.le
        exact hN n hn t hnt.le h
      · rw [cycleTails, prependCycle, ite_eq_right h]
        rcases lt_or_eq_of_le (le_of_not_gt h) with h' | he
        · exact ih h'
        · subst t
          cases n with
          | zero => exact (ht.not_ge (hmono.antitone (Nat.zero_le N))).elim
          | succ n =>
            rw [cycleTails, prependCycle, ite_eq_left (hmono (Nat.lt_succ_self n))]
            have hn : N ≤ n := by
              by_contra! hlt
              exact (ht.trans_le (hmono.antitone (Nat.succ_le_of_lt hlt))).false
            exact hN n hn _ le_rfl (hmono (Nat.lt_succ_self n))

theorem measurable_concatenateEntrance {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → ℕ → ℝ≥0} {p : Ω → ℕ → Path}
    (hτ : ∀ w, Tendsto (τ w) atTop (𝓝 0))
    (hcut : ∀ n, Measurable (fun w => τ w n))
    (hp : ∀ n t, Measurable (fun w => p w n t)) (t : ℝ≥0) :
    Measurable (fun w => concatenateEntrance (τ w) (p w) (hτ w) t) :=
  measurable_glueEntrance hτ hcut (fun n t => measurable_cycleTails hcut hp t n) t

end GrowthFragmentationMartingales.N17
