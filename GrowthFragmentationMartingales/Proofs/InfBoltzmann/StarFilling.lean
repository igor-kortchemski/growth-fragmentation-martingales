/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.DiscoveryGeometry
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open Equiv.Perm
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

abbrev StarDart (k : ℕ) := Fin k ⊕ Fin k

def starEdge (k : ℕ) : Equiv.Perm (StarDart k) := Equiv.sumComm _ _
def starVertex (k : ℕ) : Equiv.Perm (StarDart k) :=
  Equiv.sumCongr (finRotate k) (Equiv.refl _)
def starFace (k : ℕ) : Equiv.Perm (StarDart k) := (starEdge k).trans (starVertex k)

private theorem rotate_sameCycle {k : ℕ} (a b : Fin k) : (finRotate k).SameCycle a b := by
  by_cases hk : 2 ≤ k
  · have hn (i : Fin k) : finRotate k i ≠ i := by
      have hh := support_finRotate_of_le hk
      exact Equiv.Perm.mem_support.mp (hh.symm ▸ Finset.mem_univ _)
    exact (isCycle_finRotate_of_le hk).sameCycle (hn a) (hn b)
  · have he : a = b := by apply Fin.ext; omega
    exact he.sameCycle _

private theorem starFace_even_iterate {k : ℕ} (a : Fin k) (n : ℕ) :
    (starFace k)^[2 * n] (.inl a) = .inl ((finRotate k)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * n) 2, Function.iterate_add_apply, ih,
      show n + 1 = n.succ from rfl, Function.iterate_succ_apply' (finRotate k)]
    rfl

private theorem starFace_sameCycle {k : ℕ} (a b : StarDart k) : (starFace k).SameCycle a b := by
  have hh (i j : Fin k) : (starFace k).SameCycle (.inl i) (.inl j) := by
    obtain ⟨n, hn⟩ := (rotate_sameCycle i j).exists_nat_pow_eq
    refine ⟨(2 * n : ℕ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, starFace_even_iterate, ← Equiv.Perm.coe_pow, hn]
  cases a with
  | inl i =>
    cases b with
    | inl j => exact hh i j
    | inr j => exact sameCycle_apply_right.mpr (hh i j)
  | inr i =>
    cases b with
    | inl j => exact sameCycle_apply_left.mpr (hh i j)
    | inr j => exact sameCycle_apply_left.mpr (sameCycle_apply_right.mpr (hh i j))

def starRootedMap (k : ℕ) (d : StarDart k) : RootedMap where
  Dart := StarDart k
  edge := starEdge k
  vertex := starVertex k
  root := d
  edge_edge a := by cases a <;> rfl
  edge_ne a := by cases a <;> simp [starEdge]
  connected a := by
    obtain ⟨z, hz⟩ := starFace_sameCycle d a
    refine ⟨starFace k ^ z, ?_, hz⟩
    apply Subgroup.zpow_mem
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  locallyFinite _ := Set.toFinite _

def starVertexLabel {k : ℕ} : StarDart k → Option (Fin k)
  | .inl _ => none
  | .inr i => some i

def starEdgeLabel {k : ℕ} : StarDart k → Fin k
  | .inl i => i
  | .inr i => i

private theorem orbit_label_eq {α β : Type*} [Finite α] (p : Equiv.Perm α)
    (label : α → β) (h : ∀ a, label (p a) = label a) {a b : α} (hab : p.SameCycle a b) :
    label a = label b := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ← ih]

private theorem starVertex_sameCycle_iff {k : ℕ} (a b : StarDart k) :
    (starVertex k).SameCycle a b ↔ starVertexLabel a = starVertexLabel b := by
  refine ⟨orbit_label_eq _ _ (fun a => by cases a <;> rfl), ?_⟩
  cases a with
  | inl i =>
    cases b with
    | inr j => simp [starVertexLabel]
    | inl j =>
      intro _
      obtain ⟨n, hn⟩ := (rotate_sameCycle i j).exists_nat_pow_eq
      have hh (n : ℕ) : (starVertex k ^ n) (.inl i) = .inl ((finRotate k ^ n) i) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
      exact ⟨(n : ℤ), by rw [zpow_natCast, hh, hn]⟩
  | inr i =>
    cases b with
    | inl j => simp [starVertexLabel]
    | inr j =>
      intro h
      have he : i = j := Option.some.inj h
      subst j
      exact .refl _ _

private theorem starEdge_sameCycle_iff {k : ℕ} (a b : StarDart k) :
    (starEdge k).SameCycle a b ↔ starEdgeLabel a = starEdgeLabel b := by
  refine ⟨orbit_label_eq _ _ (fun a => by cases a <;> rfl), ?_⟩
  cases a <;> cases b <;> intro he
  all_goals
    change _ = _ at he
    subst_vars
    first | exact .refl _ _ | exact ⟨1, by rw [zpow_one]; rfl⟩

private noncomputable def orbitEquivOfLabel {α β : Type*} (p : Equiv.Perm α)
    (label : α → β) (hs : Surjective label)
    (h : ∀ a b, p.SameCycle a b ↔ label a = label b) :
    Quotient (Equiv.Perm.SameCycle.setoid p) ≃ β := by
  let f : Quotient (Equiv.Perm.SameCycle.setoid p) → β :=
    Quotient.lift label (fun a b hab => (h a b).mp hab)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    rcases Quotient.exists_rep a with ⟨a, rfl⟩
    rcases Quotient.exists_rep b with ⟨b, rfl⟩
    exact Quotient.sound ((h a b).mpr hab)
  · intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨Quotient.mk _ a, rfl⟩

theorem star_finitePlanar {k : ℕ} (d : StarDart k) :
    (starRootedMap k d).IsFinitePlanar := by
  have hne : Nonempty (Fin k) := by cases d <;> exact ⟨‹Fin k›⟩
  let ev := orbitEquivOfLabel (starVertex k) starVertexLabel (by
    intro x; cases x with
    | none => exact ⟨.inl (Classical.arbitrary (Fin k)), rfl⟩
    | some i => exact ⟨.inr i, rfl⟩) starVertex_sameCycle_iff
  let ee := orbitEquivOfLabel (starEdge k) starEdgeLabel (fun i => ⟨.inl i, rfl⟩) starEdge_sameCycle_iff
  let ef := orbitEquivOfLabel (starFace k) (fun _ => (PUnit.unit : PUnit.{1})) (fun _ => ⟨d, rfl⟩)
    (fun a b => ⟨fun _ => rfl, fun _ => starFace_sameCycle a b⟩)
  refine ⟨inferInstanceAs (Finite (StarDart k)), ?_⟩
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (starVertex k))) +
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (starFace k))) =
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (starEdge k))) + 2
  rw [Nat.card_congr ev, Nat.card_congr ef, Nat.card_congr ee]
  simp [Nat.add_assoc]

/-- A finite plane star, rooted at any of its darts. -/
noncomputable def starMap {k : ℕ} (d : StarDart k) : BMap where
  toRootedMap := starRootedMap k d
  planar r := ⟨_, star_finitePlanar d, Counting.agreeUpTo_self _ r⟩
  face_finite a := by
    let : Finite (starRootedMap k d).Dart := inferInstanceAs (Finite (StarDart k))
    exact Set.toFinite _
  even_degree a := by
    let label : StarDart k → Bool := fun x => x.isLeft
    have hl (x : StarDart k) : label (starFace k x) = !label x := by cases x <;> rfl
    have hi (n : ℕ) : label ((starFace k)^[n] a) = (fun b : Bool => !b)^[n] (label a) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep := Function.iterate_succ_apply' (fun b : StarDart k => starFace k b) n a
        calc
          _ = label (starFace k ((starFace k)^[n] a)) := congrArg label hstep
          _ = _ := by rw [hl, ih, Function.iterate_succ_apply']
    let p := minimalPeriod (starFace k) a
    have hp : (starFace k)^[p] a = a := iterate_minimalPeriod
    have h2 (n : ℕ) : (fun b : Bool => !b)^[2 * n] (label a) = label a := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ, Nat.add_comm (2 * n) 2, Function.iterate_add_apply, ih]
        cases label a <;> rfl
    change Even p
    by_contra hn
    have hm : p % 2 ≠ 0 := fun h => hn ⟨p / 2, by omega⟩
    have hj : p = 2 * (p / 2) + 1 := by omega
    have he := hi p
    rw [hp, hj, Function.iterate_succ_apply', h2] at he
    cases hb : label a <;> simp [hb] at he

instance {k : ℕ} (d : StarDart k) : Finite (starMap d).Dart := inferInstanceAs (Finite (StarDart k))

theorem starMap_perimeter {k : ℕ} (d : StarDart k) : (starMap d).perimeter = 2 * k := by
  have he : {a : StarDart k | (starMap d).leftFace a = (starMap d).externalFace} = univ :=
    Set.eq_univ_of_forall (fun a => Quotient.sound (starFace_sameCycle a (starEdge k d)))
  change ({a : StarDart k | (starMap d).leftFace a = (starMap d).externalFace}).ncard = _
  rw [he, Set.ncard_univ, Nat.card_sum, Nat.card_fin]
  omega

def digonVertex (k : ℕ) : Equiv.Perm (StarDart (k + 1)) :=
  Equiv.sumCongr (finRotate (k + 1)) (Equiv.swap 0 (Fin.last k))

private def digonFace (k : ℕ) : Equiv.Perm (StarDart (k + 1)) :=
  (starEdge (k + 1)).trans (digonVertex k)

private def outerL (k : ℕ) : StarDart (k + 1) := .inl 0
private def outerR (k : ℕ) : StarDart (k + 1) := .inr (Fin.last k)

private def innerDart {k : ℕ} : StarDart k → StarDart (k + 1)
  | .inl i => .inr i.castSucc
  | .inr i => .inl i.succ

private theorem innerDart_injective {k : ℕ} : Injective (@innerDart k) := by
  rintro (a | a) (b | b) h <;> simp_all [innerDart]

private theorem digonDart_cases {k : ℕ} (a : StarDart (k + 1)) :
    a = outerL k ∨ a = outerR k ∨ ∃ b, a = innerDart b := by
  cases a with
  | inl i => exact Fin.cases (Or.inl rfl) (fun b => Or.inr (Or.inr ⟨.inr b, rfl⟩)) i
  | inr i => exact Fin.lastCases (Or.inr (Or.inl rfl)) (fun b => Or.inr (Or.inr ⟨.inl b, rfl⟩)) i

private theorem digonFace_outerL (k : ℕ) : digonFace k (outerL k) = outerR k := by
  change Sum.inr (Equiv.swap 0 (Fin.last k) 0) = _
  rw [Equiv.swap_apply_left]
  rfl

private theorem digonFace_outerR (k : ℕ) : digonFace k (outerR k) = outerL k := by
  change Sum.inl (finRotate (k + 1) (Fin.last k)) = _
  rw [finRotate_last]
  rfl

private theorem digonFace_inner {k : ℕ} :
    Semiconj (@innerDart k) (starFace k) (digonFace k) := by
  rintro (i | i)
  · change Sum.inl i.succ = Sum.inl (finRotate (k + 1) i.castSucc)
    congr 1
    exact (finRotate_of_lt i.isLt).symm
  · change Sum.inr (finRotate k i).castSucc = Sum.inr (Equiv.swap 0 (Fin.last k) i.succ)
    congr 1
    by_cases h : i.val + 1 = k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have hi : i = Fin.last j := Fin.ext (by simpa using h)
      subst i
      rw [finRotate_last, show (Fin.last j).succ = Fin.last (j + 1) from rfl, Equiv.swap_apply_right]
      rfl
    · have hlt : i.val + 1 < k := by omega
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (fun he => h (congrArg Fin.val he))]
      rw [finRotate_apply]
      apply Fin.ext
      simp [Fin.add_def, Nat.mod_eq_of_lt hlt]

private def digonFaceLabel {k : ℕ} (a : StarDart (k + 1)) : Bool :=
  if a = outerL k ∨ a = outerR k then false else true

private theorem digonFaceLabel_inner {k : ℕ} (d : StarDart k) :
    digonFaceLabel (innerDart d) = true := by
  cases d with
  | inl i =>
    have h : i.castSucc ≠ Fin.last k := fun he => (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
    simp [digonFaceLabel, innerDart, outerL, outerR, h]
  | inr i => simp [digonFaceLabel, innerDart, outerL, outerR]

private theorem digonFace_sameCycle_iff {k : ℕ} (a b : StarDart (k + 1)) :
    (digonFace k).SameCycle a b ↔ digonFaceLabel a = digonFaceLabel b := by
  have hL : digonFaceLabel (outerL k) = false := by simp [digonFaceLabel]
  have hR : digonFaceLabel (outerR k) = false := by simp [digonFaceLabel]
  refine ⟨orbit_label_eq _ _ (fun x => ?_), ?_⟩
  · rcases digonDart_cases x with rfl | rfl | ⟨x, rfl⟩
    · rw [digonFace_outerL, hL, hR]
    · rw [digonFace_outerR, hL, hR]
    · rw [← digonFace_inner x, digonFaceLabel_inner, digonFaceLabel_inner]
  · have ho : (digonFace k).SameCycle (outerL k) (outerR k) :=
      ⟨1, by rw [zpow_one, digonFace_outerL]⟩
    rcases digonDart_cases a with rfl | rfl | ⟨a, rfl⟩ <;>
      rcases digonDart_cases b with rfl | rfl | ⟨b, rfl⟩ <;>
      simp only [hL, hR, digonFaceLabel_inner, Bool.false_eq_true, Bool.true_eq_false,
        false_implies] <;> try solve
          | intro _; assumption
          | intro _; exact ho.symm
          | intro _; exact Equiv.Perm.SameCycle.refl _ _
    intro _
    obtain ⟨n, hn⟩ := (starFace_sameCycle a b).exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, ← digonFace_inner.iterate_right n a,
        ← Equiv.Perm.coe_pow, hn]

private def digonVertexLabel {k : ℕ} (hk : 0 < k) (a : StarDart (k + 1)) : Option (Fin k) :=
  match a with
  | .inl _ => none
  | .inr i => some (Fin.lastCases ⟨0, hk⟩ id i)

private theorem digonVertexLabel_inr_castSucc {k : ℕ} {hk : 0 < k} (i : Fin k) :
    digonVertexLabel hk (.inr i.castSucc) = some i := by simp [digonVertexLabel]

private theorem digonVertex_sameCycle_iff {k : ℕ} (hk : 0 < k) (a b : StarDart (k + 1)) :
    (digonVertex k).SameCycle a b ↔ digonVertexLabel hk a = digonVertexLabel hk b := by
  let z : Fin k := ⟨0, hk⟩
  have hz : z.castSucc = 0 := rfl
  have hlast : digonVertexLabel hk (.inr (Fin.last k)) = some z := by
    simp [digonVertexLabel, z]
  have hs : (digonVertex k).SameCycle (.inr (Fin.last k)) (.inr z.castSucc) :=
    ⟨1, by
      rw [zpow_one]
      change Sum.inr (Equiv.swap 0 (Fin.last k) (Fin.last k)) = _
      rw [Equiv.swap_apply_right, hz]⟩
  have hswap (i : Fin k) (hi : i ≠ z) : Equiv.swap (0 : Fin (k + 1)) (Fin.last k) i.castSucc = i.castSucc :=
    Equiv.swap_apply_of_ne_of_ne (fun he => hi (Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) he)))
      (fun he => (Nat.ne_of_lt i.isLt) (congrArg Fin.val he))
  refine ⟨orbit_label_eq _ _ (fun x => ?_), ?_⟩
  · cases x with
    | inl i => rfl
    | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change digonVertexLabel hk (.inr (Equiv.swap 0 (Fin.last k) (Fin.last k))) = _
        rw [Equiv.swap_apply_right, ← hz, digonVertexLabel_inr_castSucc, hlast]
      · change digonVertexLabel hk (.inr (Equiv.swap 0 (Fin.last k) j.castSucc)) = _
        by_cases hj : j = z
        · rw [hj, hz, Equiv.swap_apply_left, ← hz, hlast, digonVertexLabel_inr_castSucc]
        · rw [hswap j hj]
  · cases a with
    | inl i =>
      cases b with
      | inr j => simp [digonVertexLabel]
      | inl j =>
        intro _
        obtain ⟨n, hn⟩ := (rotate_sameCycle i j).exists_nat_pow_eq
        have hpow (n : ℕ) : (digonVertex k ^ n) (.inl i) = .inl ((finRotate (k + 1) ^ n) i) := by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
        exact ⟨(n : ℤ), by rw [zpow_natCast, hpow, hn]⟩
    | inr i =>
      cases b with
      | inl j => simp [digonVertexLabel]
      | inr j =>
        refine Fin.lastCases ?_ (fun a => ?_) i
        · refine Fin.lastCases (fun _ => .refl _ _) (fun b hb => ?_) j
          rw [hlast, digonVertexLabel_inr_castSucc, Option.some.injEq] at hb
          rwa [← hb]
        · refine Fin.lastCases (fun ha => ?_) (fun b hab => ?_) j
          · rw [digonVertexLabel_inr_castSucc, hlast, Option.some.injEq] at ha
            rw [ha]
            exact hs.symm
          · rw [digonVertexLabel_inr_castSucc, digonVertexLabel_inr_castSucc, Option.some.injEq] at hab
            rw [hab]

def digonRootedMap {k : ℕ} (hk : 0 < k) : RootedMap where
  Dart := StarDart (k + 1)
  edge := starEdge (k + 1)
  vertex := digonVertex k
  root := Sum.inr 0
  edge_edge a := by cases a <;> rfl
  edge_ne a := by cases a <;> simp [starEdge]
  connected a := by
    have H (i : Fin (k + 1)) : ∃ g ∈ Subgroup.closure ({starEdge (k + 1), digonVertex k} :
        Set (Equiv.Perm (StarDart (k + 1)))), g (Sum.inr 0) = Sum.inl i := by
      obtain ⟨n, hn⟩ := (digonVertex_sameCycle_iff hk (.inl 0) (.inl i)).mpr rfl
      refine ⟨digonVertex k ^ n * starEdge (k + 1), ?_, hn⟩
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) n)
        (Subgroup.subset_closure (by simp))
    cases a with
    | inl i => exact H i
    | inr i =>
      obtain ⟨g, hg, he⟩ := H i
      exact ⟨starEdge (k + 1) * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg,
        by rw [Equiv.Perm.mul_apply, he]; rfl⟩
  locallyFinite _ := Set.toFinite _

theorem digon_finitePlanar {k : ℕ} (hk : 0 < k) : (digonRootedMap hk).IsFinitePlanar := by
  let ev := orbitEquivOfLabel (digonVertex k) (digonVertexLabel hk) (by
    intro x; cases x with
    | none => exact ⟨.inl 0, rfl⟩
    | some i => exact ⟨.inr i.castSucc, digonVertexLabel_inr_castSucc i⟩) (digonVertex_sameCycle_iff hk)
  let ee := orbitEquivOfLabel (starEdge (k + 1)) starEdgeLabel (fun i => ⟨.inl i, rfl⟩) starEdge_sameCycle_iff
  let ef := orbitEquivOfLabel (digonFace k) digonFaceLabel (by
    intro x; cases x with
    | false => exact ⟨outerL k, by simp [digonFaceLabel]⟩
    | true => exact ⟨innerDart (.inl ⟨0, hk⟩), digonFaceLabel_inner _⟩) digonFace_sameCycle_iff
  refine ⟨inferInstanceAs (Finite (StarDart (k + 1))), ?_⟩
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (digonVertex k))) +
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (digonFace k))) =
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (starEdge (k + 1)))) + 2
  rw [Nat.card_congr ev, Nat.card_congr ef, Nat.card_congr ee]
  simp

private theorem digon_period_outerL (k : ℕ) : minimalPeriod (digonFace k) (outerL k) = 2 := by
  have hp : IsPeriodicPt (digonFace k) 2 (outerL k) := by
    change digonFace k (digonFace k (outerL k)) = outerL k
    rw [digonFace_outerL, digonFace_outerR]
  have hd := hp.minimalPeriod_dvd
  have hne : minimalPeriod (digonFace k) (outerL k) ≠ 1 := by
    intro he
    have hm := iterate_minimalPeriod (f := digonFace k) (x := outerL k)
    rw [he, Function.iterate_one, digonFace_outerL] at hm
    cases hm
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hpos : 0 < minimalPeriod (digonFace k) (outerL k) := Nat.pos_of_dvd_of_pos hd (by decide)
  omega

private theorem digon_period_outerR (k : ℕ) : minimalPeriod (digonFace k) (outerR k) = 2 := by
  rw [← digonFace_outerL, minimalPeriod_apply, digon_period_outerL]
  exact (minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [digon_period_outerL]; decide))

private theorem digon_period_inner {k : ℕ} (a : StarDart k) :
    minimalPeriod (digonFace k) (innerDart a) = 2 * k := by
  have hs : minimalPeriod (starFace k) a = 2 * k := by
    change minimalPeriod (starMap (starEdge k a)).face a = _
    rw [← faceDeg_eq_period (starMap (starEdge k a)) a]
    let m := starMap (starEdge k a)
    have hroot : m.edge m.root = a := by
      change starEdge k (starEdge k a) = a
      cases a <;> rfl
    change m.faceDeg (m.leftFace a) = _
    rw [← hroot]
    exact starMap_perimeter _
  have he (n : ℕ) : IsPeriodicPt (digonFace k) n (innerDart a) ↔ IsPeriodicPt (starFace k) n a := by
    change _ = _ ↔ _ = _
    rw [← digonFace_inner.iterate_right n a, innerDart_injective.eq_iff]
  apply Nat.dvd_antisymm
  · exact ((he (2 * k)).mpr (hs ▸ isPeriodicPt_minimalPeriod (starFace k) a)).minimalPeriod_dvd
  · rw [← hs]
    exact ((he _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

/-- A digon with one inner face of degree twice the parameter. -/
noncomputable def digonMap {k : ℕ} (hk : 0 < k) : BMap where
  toRootedMap := digonRootedMap hk
  planar r := ⟨_, digon_finitePlanar hk, Counting.agreeUpTo_self _ r⟩
  face_finite _ := by
    let : Finite (digonRootedMap hk).Dart := inferInstanceAs (Finite (StarDart (k + 1)))
    exact Set.toFinite _
  even_degree a := by
    change Even (minimalPeriod (digonFace k) a)
    rcases digonDart_cases a with rfl | rfl | ⟨a, rfl⟩
    · rw [digon_period_outerL]; decide
    · rw [digon_period_outerR]; decide
    · rw [digon_period_inner]; exact ⟨k, by omega⟩

instance {k : ℕ} (hk : 0 < k) : Finite (digonMap hk).Dart :=
  inferInstanceAs (Finite (StarDart (k + 1)))

theorem digonMap_perimeter {k : ℕ} (hk : 0 < k) : (digonMap hk).perimeter = 2 := by
  have hp := faceDeg_eq_period (digonMap hk) (outerL k)
  change (digonMap hk).perimeter = minimalPeriod (digonFace k) (outerL k) at hp
  rw [hp, digon_period_outerL]

/-- Every dart opposite the exterior of the digon belongs to its unique
internal face. -/
theorem digonMap_boundary_opposite {k : ℕ} (hk : 0 < k) {a : (digonMap hk).Dart}
    (ha : (digonMap hk).leftFace a = (digonMap hk).externalFace) :
    (digonMap hk).leftFace ((digonMap hk).edge a) ≠ (digonMap hk).externalFace ∧
      minimalPeriod (digonMap hk).face ((digonMap hk).edge a) = 2 * k := by
  have hcyc : (digonFace k).SameCycle a (outerL k) := Quotient.exact ha
  have hlabel := (digonFace_sameCycle_iff _ _).mp hcyc
  have hob : ∃ b : StarDart k, (digonMap hk).edge a = innerDart b := by
    rcases digonDart_cases a with rfl | rfl | ⟨a, rfl⟩
    · exact ⟨.inl ⟨0, hk⟩, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact ⟨.inr (Fin.last j), rfl⟩
    · rw [digonFaceLabel_inner, show digonFaceLabel (outerL k) = false by simp [digonFaceLabel]] at hlabel
      cases hlabel
  obtain ⟨b, hb⟩ := hob
  refine ⟨?_, ?_⟩
  · intro he
    have hh : (digonFace k).SameCycle (innerDart b) (outerL k) := hb ▸ Quotient.exact he
    have hh' := (digonFace_sameCycle_iff _ _).mp hh
    rw [digonFaceLabel_inner, show digonFaceLabel (outerL k) = false by simp [digonFaceLabel]] at hh'
    cases hh'
  · change minimalPeriod (digonFace k) ((digonMap hk).edge a) = _
    rw [hb, digon_period_inner]

end GrowthFragmentationMartingales.InfBoltzmann
