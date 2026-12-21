/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerAlgorithm
public import GrowthFragmentationMartingales.Proofs.T68.TurnGeometry

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles

namespace GrowthFragmentationMartingales.T68

private noncomputable def riseOption {D : Type*} (h : D → WithTop ℕ) (a b : D) : Option D :=
  if h a < h b then some a else none

private theorem clockwiseRises_zip {D : Type*} (h : D → WithTop ℕ) (a : D) (l : List D) :
    clockwiseRises h a l = (l.zipWith (riseOption h) (l.tail ++ [a])).filterMap id := by
  induction l with
  | nil => simp [clockwiseRises]
  | cons b l ih =>
    cases l with
    | nil =>
      by_cases hh : h b < h a <;> simp [clockwiseRises, riseOption, hh]
    | cons c l =>
      rw [clockwiseRises, List.headD_cons, ih]
      by_cases hh : h b < h c <;> simp [riseOption, hh]

private theorem boundaryRises_zip {D : Type*} (h : D → WithTop ℕ) (l : List D) :
    boundaryRises h l = (l.zipWith (riseOption h) (l.rotate 1)).filterMap id := by
  cases l with
  | nil => simp [boundaryRises]
  | cons a l =>
    rw [boundaryRises, clockwiseRises_zip]
    simp

private theorem mem_boundaryRises_rotated_iff {D : Type*} (h : D → WithTop ℕ)
    {l l' : List D} (hr : l ~r l') (d : D) :
    d ∈ boundaryRises h l ↔ d ∈ boundaryRises h l' := by
  obtain ⟨k, rfl⟩ := hr
  have he : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [boundaryRises_zip, boundaryRises_zip, he, ← List.zipWith_rotate_distrib _ _ _
    _ (List.length_rotate _ _).symm]
  simp only [List.mem_filterMap, List.mem_rotate]

private theorem clockwiseRises_eq_nil {D : Type*} (h : D → WithTop ℕ) (d : D)
    {arc : List D} (hc : arc.IsChain (fun a b => h b ≤ h a))
    (hlo : ∀ a ∈ arc, h d ≤ h a) : clockwiseRises h d arc = [] := by
  induction arc with
  | nil => simp [clockwiseRises]
  | cons a l ih =>
    cases l with
    | nil => simp [clockwiseRises, not_lt_of_ge (hlo a (by simp))]
    | cons b l =>
      have hh := List.isChain_cons_cons.mp hc
      have hba : h b ≤ h a := hh.1
      rw [clockwiseRises, List.headD_cons, ite_eq_right (not_lt_of_ge hba), List.nil_append]
      exact ih hh.2 (fun x hx => hlo x (List.mem_cons_of_mem _ hx))

theorem eq_of_rotated_cons {D : Type*} {d : D} {l l' : List D}
    (hn : (d :: l).Nodup) (hr : d :: l ~r d :: l') : l = l' := by
  obtain ⟨k, _, hk⟩ := List.isRotated_iff_mod.mp hr
  let i := k % (d :: l).length
  have hi : i < (d :: l).length := Nat.mod_lt _ (by simp)
  have he : (d :: l).rotate i = d :: l' := (List.rotate_mod _ _).trans hk
  have hh : (d :: l)[i] = d := by
    simpa only [List.head?_rotate hi, List.head?_cons, List.getElem?_eq_getElem hi,
      Option.some.injEq] using congrArg List.head? he
  have hz : i = 0 := (hn.getElem_inj_iff (hj := by simp)).mp hh
  simpa only [hz, List.rotate_zero, List.cons.injEq, true_and] using he

/-- On a cycle with a single contiguous lower block and a single contiguous
upper block, the clockwise rule leaves an upper-then-lower arc after the
selected minimum-height dart. Either block may be empty in the arc. -/
theorem layerAlgorithm_turnArc {m : BMap} {e : WithHoles m.toRootedMap}
    (hf : P63.Frontier e) {d a : m.Dart} {cy upper lower : List m.Dart}
    (hd : layerAlgorithm.next m e = some d) (hc : cy ∈ e.holes) (hdc : d ∈ cy)
    (hr : cy ~r a :: (upper ++ lower)) (r : ℕ)
    (ha : exploredHeight e (m.edge a) = r)
    (hu : ∀ x ∈ upper, exploredHeight e (m.edge x) = (r + 1 : ℕ))
    (hl : ∀ x ∈ lower, exploredHeight e (m.edge x) = r)
    (hlo : exploredHeight e (m.edge d) = r) :
    TurnArc (fun x => decide (exploredHeight e (m.edge x) = r)) (after d cy) := by
  classical
  let h (x : m.Dart) := exploredHeight e (m.edge x)
  let low (x : m.Dart) := decide (h x = (r : WithTop ℕ))
  change TurnArc low (after d cy)
  change h a = _ at ha
  change (∀ x ∈ upper, h x = _) at hu
  change (∀ x ∈ lower, h x = _) at hl
  have hrot : cy ~r d :: after d cy := ⟨_, (cons_after hdc).symm⟩
  have hn := (List.nodup_flatten.mp hf.nodup).1 _ hc
  by_cases hu0 : upper = []
  · subst upper
    refine ⟨[], after d cy, (List.nil_append _).symm, by simp, ?_⟩
    intro x hx
    have H := hr.mem_iff.mp (hrot.mem_iff.mpr (List.mem_cons_of_mem _ hx))
    simp only [List.nil_append, List.mem_cons] at H
    rcases H with rfl | H
    · exact decide_eq_true ha
    · exact decide_eq_true (hl x H)
  · obtain ⟨b, u, rfl⟩ := List.exists_cons_of_ne_nil hu0
    have hlt : (r : WithTop ℕ) < ((r + 1 : ℕ) : WithTop ℕ) :=
      WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)
    have hchain : ((b :: u) ++ lower).IsChain (fun x y => h y ≤ h x) := by
      apply List.Pairwise.isChain
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · apply List.pairwise_of_forall_sublist
        intro x y hxy
        rw [hu x (hxy.subset (by simp)), hu y (hxy.subset (by simp))]
      · apply List.pairwise_of_forall_sublist
        intro x y hxy
        rw [hl x (hxy.subset (by simp)), hl y (hxy.subset (by simp))]
      · intro x hx y hy
        rw [hu x hx, hl y hy]
        exact hlt.le
    have hrises : boundaryRises h (a :: ((b :: u) ++ lower)) = [a] := by
      rw [boundaryRises, clockwiseRises, clockwiseRises_eq_nil h a hchain]
      · simp only [List.cons_append, List.headD_cons, ha, hu b (List.mem_cons_self ..),
          ite_eq_left hlt, List.append_nil]
      · intro x hx
        rw [ha]
        rcases List.mem_append.mp hx with hx | hx
        · exact (hu x hx).symm ▸ hlt.le
        · exact (hl x hx).symm ▸ le_rfl
    have haa : a ∈ boundaryRises h cy :=
      (mem_boundaryRises_rotated_iff h hr a).mpr (by rw [hrises]; simp)
    obtain ⟨c, hcm, hdR⟩ := layerAlgorithm_prefers_rise hd cy hc haa (ha.trans hlo.symm).le
    have hdm : d ∈ c := by
      have hh : d ∈ layerCandidates h [c] := by
        exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨c, by simp, hdR⟩))
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
        (mem_layerCandidates h [c] d).mp hh
    have hcc : cy = c := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hcm
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact False.elim ((List.pairwise_iff_getElem.mp hf.holes_disjoint i j i.isLt j.isLt h)
          (by simpa only [← List.get_eq_getElem, hi] using hdc)
          (by simpa only [← List.get_eq_getElem, hj] using hdm))
      · rw [← hi, ← hj, Fin.ext h]
      · exact False.elim ((List.pairwise_iff_getElem.mp hf.holes_disjoint j i j.isLt i.isLt h)
          (by simpa only [← List.get_eq_getElem, hj] using hdm)
          (by simpa only [← List.get_eq_getElem, hi] using hdc))
    have hda : d = a := by
      rw [← hcc] at hdR
      simpa only [hrises, List.mem_singleton] using (mem_boundaryRises_rotated_iff h hr d).mp hdR
    subst d
    rw [eq_of_rotated_cons (hrot.nodup_iff.mp hn) (hrot.symm.trans hr)]
    exact ⟨_, _, rfl, fun x hx => decide_eq_false (hu x hx ▸ hlt.ne'),
      fun x hx => decide_eq_true (hl x hx)⟩

end GrowthFragmentationMartingales.T68
