/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PointedWatch
public import GrowthFragmentationMartingales.Proofs.P66.MarkedCylinderStep

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

/-- The selected marked perimeter of a finite pointed map is peeled at
the given full exploration time. -/
def PointedWatchAt (A : EdgePeelingAlgorithm) (k j : ℕ) (u : PMap) : Prop :=
  ∃ (r : ℕ) (b : List u.map.Dart) (d : u.map.Dart),
    b ∈ (A.explore u.map j).holes ∧ u.pt ∈ fillingVertices b ∧
    A.distSeq u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) k = (r, some b) ∧
    r ≤ j ∧ A.next u.map (A.explore u.map j) = some d ∧ d ∈ b ∧
    ∀ t, r ≤ t → t < j → ∀ v ∈ b, A.next u.map (A.explore u.map t) ≠ some v

abbrev PointedWatchIndex (A : EdgePeelingAlgorithm) (ℓ : ℕ) :=
  Σ j : ℕ, Σ x : allMapClasses ℓ, Fin (A.explore (Quotient.out x.val) j).holes.length

def PointedWatchIndex.cylinder {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (a : PointedWatchIndex A ℓ) : Set PMap :=
  pointedCylinder A (Quotient.out a.2.1.val) a.1 a.2.2.val

def PointedWatchIndex.finiteCylinder {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    (a : PointedWatchIndex A ℓ) : Set PMap :=
  a.cylinder ∩ {u | Finite u.map.Dart}

theorem pointedWatchIndex_countable (A : EdgePeelingAlgorithm) (ℓ : ℕ) :
    Countable (PointedWatchIndex A ℓ) := by
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  infer_instance

theorem PointedWatchAt.time_eq {A : EdgePeelingAlgorithm} {k j j' : ℕ} {u : PMap}
    (h : PointedWatchAt A k j u) (h' : PointedWatchAt A k j' u) : j = j' := by
  obtain ⟨r, b, d, _, _, hs, hr, hn, hd, hf⟩ := h
  obtain ⟨r', b', d', _, _, hs', hr', hn', hd', hf'⟩ := h'
  obtain ⟨hrr, hcc⟩ := Prod.mk.inj (hs.symm.trans hs')
  have hcc' := Option.some.inj hcc
  apply le_antisymm
  · by_contra! hlt
    exact hf j' (hrr ▸ hr') hlt d' (hcc' ▸ hd') hn'
  · by_contra! hlt
    exact hf' j (hrr.symm ▸ hr) hlt d (hcc'.symm ▸ hd) hn

private theorem index_le_of_common_first_peel {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {u : PMap} [Finite u.map.Dart] {k k' j : ℕ}
    (h : PointedWatchAt A k j u) (h' : PointedWatchAt A k' j u) : k' ≤ k := by
  obtain ⟨r, b, d, _, _, hs, hr, hn, hd, hf⟩ := h
  obtain ⟨r', b', _, _, _, hs', hr', _, _, _⟩ := h'
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  have hn' := distSeq_succ_of_first A u.map pick hs hr hn hd hf
  by_contra! hh
  have hmon := distSeq_time_monotone A hA u.map pick (fun h => List.mem_of_find?_eq_some h)
    (Nat.succ_le_of_lt hh)
  change (A.distSeq u.map pick (k + 1)).1 ≤ (A.distSeq u.map pick k').1 at hmon
  rw [hn', hs'] at hmon
  have : j + 1 ≤ r' := hmon
  omega

theorem pointedWatchAt_index_eq {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {u : PMap} [Finite u.map.Dart] {k k' j : ℕ}
    (h : PointedWatchAt A k j u) (h' : PointedWatchAt A k' j u) : k = k' :=
  le_antisymm (index_le_of_common_first_peel hA h' h) (index_le_of_common_first_peel hA h h')

/-- The positive part of the pointed watch is covered by its finite
marked cylinders. -/
theorem exists_pointedWatchIndex {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {ℓ k : ℕ} (u : PMap) [Finite u.map.Dart] (hper : u.map.perimeter = 2 * ℓ)
    (hk : 0 < A.perimPointed u k) :
    ∃ a : PointedWatchIndex A ℓ, u ∈ a.cylinder ∧ PointedWatchAt A k a.1 u := by
  obtain ⟨j, r, b, d, hb, hm, hs, hr, hn, hd, hf⟩ := exists_pointedWatch hA u hk
  obtain ⟨x, hx⟩ := exists_perimeter_class_explore_same A u.map (finite_hasFiniteApproximants _) hper j
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp hb
  let a' : Fin (A.explore (Quotient.out x.val) j).holes.length :=
    ⟨a.val, (same_hole_count hx).symm ▸ a.isLt⟩
  have he : (A.explore u.map j).holes[a'.val]? = some b :=
    (List.getElem?_eq_getElem a.isLt).trans (congrArg some ha)
  exact ⟨⟨j, x, a'⟩, ⟨hx, fun c hc => Option.some.inj (he.symm.trans hc) ▸ hm⟩,
    r, b, d, hb, hm, hs, hr, hn, hd, hf⟩

theorem pointedWatchAt_for_trace {A : EdgePeelingAlgorithm} {j : ℕ} {u : PMap}
    (T : FrontierMark A u.map (fun b => u.pt ∈ fillingVertices b) j)
    {d : u.map.Dart} (hd : d ∈ T.hole j) (hn : A.next u.map (A.explore u.map j) = some d) :
    PointedWatchAt A (T.peels j) j u := by
  obtain ⟨r, hr, hs, hf⟩ := T.distSeq_at (s := j) le_rfl
  exact ⟨r, T.hole j, d, T.mem _ le_rfl, T.marked _ le_rfl, hs, hr, hn, hd, hf⟩

theorem PointedWatchAt.transport {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive) {ℓ k : ℕ}
    {a : PointedWatchIndex A ℓ} {u v : PMap} [Finite u.map.Dart] [Finite v.map.Dart]
    (hu : u ∈ a.cylinder) (hv : v ∈ a.cylinder) (hU : PointedWatchAt A k a.1 u) :
    PointedWatchAt A k a.1 v ∧ ∀ i ≤ k, A.perimPointed u i = A.perimPointed v i := by
  let j := a.1
  let m := Quotient.out a.2.1.val
  let : Finite m.Dart := allMapClasses_out_finite _
  let i₀ := a.2.2
  let b := matchingHole A j hu.1 i₀
  let c := matchingHole A j hv.1 i₀
  have hb := matchingHole_lookup A j hu.1 i₀
  have hc := matchingHole_lookup A j hv.1 i₀
  have hbm := matchingHole_mem A j hu.1 i₀
  have hcm := matchingHole_mem A j hv.1 i₀
  let U := pointedFrontierMark A u hbm (hu.2 _ hb)
  let V := pointedFrontierMark A v hcm (hv.2 _ hc)
  obtain ⟨he, hprefix⟩ := pointedWatch_agreement i₀ hu hv b c hb hc
  change U.peels j = V.peels j at he
  have hbn := U.unique j le_rfl b hbm (hu.2 _ hb)
  have hcn := V.unique j le_rfl c hcm (hv.2 _ hc)
  have hU' := hU
  obtain ⟨r, b', d, hb', hb'm, hs, hr, hn, hd, hf⟩ := hU'
  have hB := U.unique j le_rfl b' hb' hb'm
  have hdu : d ∈ U.hole j := hB ▸ hd
  have hTrace := pointedWatchAt_for_trace U hdu hn
  have hku := pointedWatchAt_index_eq hA hU hTrace
  obtain ⟨f, hfu⟩ := hu.1
  obtain ⟨g, hgv⟩ := hv.1
  have H := peelHistoryMap_of_historyIso A hfu
  have H' := peelHistoryMap_of_historyIso A hgv
  rw [H.next j le_rfl] at hn
  change (A.next m (A.explore m j)).map (across f) = some d at hn
  cases hd₀ : A.next m (A.explore m j) with
  | none => simp [hd₀] at hn
  | some d₀ =>
    have hdd : across f d₀ = d := by simpa only [hd₀, Option.map_some, Option.some.injEq] using hn
    let x := (A.explore m j).holes[i₀]
    have hx : x ∈ (A.explore m j).holes := List.getElem_mem i₀.isLt
    have hl (w : BMap) {f : m.Dart → w.Dart} (hf : IsIso f (A.explore m j) (A.explore w j)) :
        (A.explore w j).holes[i₀.val]? = some (x.map (across f)) := by
      rw [slot_lookup_map hf, List.getElem?_eq_getElem i₀.isLt, Option.map_some]
      rfl
    have hxb : b = x.map (across f) := Option.some.inj (hb.symm.trans (hl u.map hfu))
    have hxc : c = x.map (across g) := Option.some.inj (hc.symm.trans (hl v.map hgv))
    have hdx : d₀ ∈ x := (H.mem_map_iff le_rfl hd₀ hx).mp (by
      rw [← hxb, hbn, hdd]
      exact hdu)
    have hdc : across g d₀ ∈ V.hole j := by
      rw [← hcn, hxc]
      exact List.mem_map_of_mem hdx
    have hnv : A.next v.map (A.explore v.map j) = some (across g d₀) := by
      rw [H'.next j le_rfl, hd₀, Option.map_some]
    have hT := pointedWatchAt_for_trace V hdc hnv
    have hk : k = V.peels j := hku.trans he
    exact ⟨hk.symm ▸ hT, fun i hi => hprefix i (hku ▸ hi)⟩

theorem PointedWatchIndex.finiteCylinder_eq {A : EdgePeelingAlgorithm} {ℓ : ℕ}
    {a b : PointedWatchIndex A ℓ} {u : PMap} (ha : u ∈ a.finiteCylinder)
    (hb : u ∈ b.finiteCylinder) (ht : a.1 = b.1) :
    a.finiteCylinder = b.finiteCylinder := by
  obtain ⟨j, x, i⟩ := a
  obtain ⟨j', x', i'⟩ := b
  change j = j' at ht
  subst j'
  have ha₁ := ha.1.1
  have hb₁ := hb.1.1
  let : Finite u.map.Dart := ha.2
  let c := matchingHole A j ha₁ i
  let c' := matchingHole A j hb₁ i'
  have hc := matchingHole_lookup A j ha₁ i
  have hc' := matchingHole_lookup A j hb₁ i'
  have he := pointed_hole_unique A u j (matchingHole_mem A j ha₁ i) (matchingHole_mem A j hb₁ i')
    (ha.1.2 _ hc) (hb.1.2 _ hc')
  have hei := frontier_slot_eq (frontier_of_reachable (perimeter_pos u.map) (explore_reachable A u.map j))
    hc (he.symm ▸ hc')
  have v (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w j)
  have hs := same_trans (v _) ha₁ (same_symm (v _) (v _) hb₁)
  have hh := markedCylinder_congr PMap.map (fun w c => w.pt ∈ fillingVertices c) (i := i.val) hs
  change pointedCylinder A (Quotient.out x.val) j i.val =
    pointedCylinder A (Quotient.out x'.val) j i.val at hh
  change pointedCylinder A (Quotient.out x.val) j i.val ∩ _ =
    pointedCylinder A (Quotient.out x'.val) j i'.val ∩ _
  rw [hh, hei]

end GrowthFragmentationMartingales.P66
