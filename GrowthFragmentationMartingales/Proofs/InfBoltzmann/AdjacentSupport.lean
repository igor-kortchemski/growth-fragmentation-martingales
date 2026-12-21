/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.StarFilling
public import GrowthFragmentationMartingales.Proofs.P63.GlueEuler
public import GrowthFragmentationMartingales.Proofs.P63.GlueReconstruct
public import GrowthFragmentationMartingales.Proofs.P63.GlueFill

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private def starContourStep (k : ℕ) : Equiv.Perm (StarDart k) :=
  (starEdge k).trans (starVertex k).symm

private theorem starContour_at {k : ℕ} (d : StarDart k) (j : ℕ) :
    contour (starMap d).toRootedMap j = (starContourStep k ^ j) d := by
  rfl

/-- At any prescribed pair of consecutive cyclic boundary slots, a
suitably rooted star pairs those two slots to each other. -/
theorem exists_star_adjacent {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ∃ (d : StarDart k), (starMap d).edge (contour (starMap d).toRootedMap j) =
      contour (starMap d).toRootedMap (j + 1) := by
  let a : StarDart k := .inl ⟨0, hk⟩
  let d := (starContourStep k ^ j).symm a
  refine ⟨d, ?_⟩
  have he : contour (starMap d).toRootedMap j = a :=
    (starContour_at d j).trans ((starContourStep k ^ j).apply_symm_apply a)
  rw [he, contour, Function.iterate_succ_apply']
  have hh : (fun b => (starMap d).vertex.symm ((starMap d).edge b))^[j] (starMap d).root = a := he
  rw [hh]
  rfl

/-- Every positive-perimeter hole admits a finite completion pairing
a prescribed slot with its cyclic successor. The completed map agrees
with the parent history on its exposed faces and settled edges. -/
theorem exists_adjacent_completion {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (he : EdgeReachable e) (h : Frontier e) (i : Fin e.holes.length) (j : ℕ)
    (hj : j < e.holes[i].length) :
    ∃ (u : BMap), Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      ∃ (f : m.Dart → u.Dart), SideEmbedding e f ∧
        u.edge (across f e.holes[i][j]) =
          across f ((e.holes[i]).get ⟨(j + 1) % (e.holes[i]).length, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, hk⟩ := cutRootedMap_even_perimeter h (List.getElem_mem i.isLt)
  rw [cutRootedMap_perimeter] at hk
  change e.holes[i].length = k + k at hk
  have hkpos : 0 < k := by omega
  obtain ⟨d, hd⟩ := exists_star_adjacent hkpos j
  let U : GlueData e :=
    { filling := fun a => if a = i then starMap d else (cutGlueData h).filling a
      perimeter := fun a => by
        by_cases ha : a = i
        · subst a
          rw [ite_eq_left rfl, starMap_perimeter, hk]
          omega
        · rw [ite_eq_right ha, (cutGlueData h).perimeter] }
  have (a : Fin e.holes.length) : Finite (U.filling a).Dart := by
    change Finite ((if a = i then starMap d else (cutGlueData h).filling a) : BMap).Dart
    split_ifs <;> infer_instance
  let hp := U.glued_finitePlanar h he
  let u := U.gluedBMap h hp
  let f := U.embed h
  have hU : U.filling i = starMap d := ite_eq_left rfl
  have hper : (U.filling i).perimeter = e.holes[i].length := U.perimeter i
  have hd' : (U.filling i).edge (contour (U.filling i).toRootedMap j) =
      contour (U.filling i).toRootedMap (j + 1) := by
    rw [hU]
    exact hd
  refine ⟨u, hp.1, U.gluedBMap_perimeter h hp, f, U.sideEmbedding h hp, ?_⟩
  have hb (a : ℕ) (ha : a < e.holes[i].length) :
      U.fillingEmbed h i (contour (U.filling i).toRootedMap a) =
        across f e.holes[i][a] := by
    have H := congrArg (fun l : List u.Dart => l[a]?) (U.fillingEmbed_boundary h i)
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem
      (show a < (U.filling i).boundary.length by rwa [length_boundary, hper]),
      List.getElem?_eq_getElem ha] at H
    simpa only [Option.map_some, Option.some.injEq, getElem_boundary] using H
  have hjnext : (j + 1) % e.holes[i].length < e.holes[i].length := Nat.mod_lt _ (by omega)
  change (U.gluedMap h).edge (across f e.holes[i][j]) =
    across f e.holes[i][(j + 1) % e.holes[i].length]
  rw [← hb j hj, ← U.fillingEmbed_edge h i, hd',
    ← contour_mod (perimeter_pos (U.filling i)) (j + 1), hper]
  exact hb _ hjnext

/-- If the chosen hole has at least two sides, there is a finite map
realizing the same parent history in which the chosen dart is paired
with the very next frontier dart. -/
theorem exists_adjacent_child (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)
    {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {i : Fin (A.explore m n).holes.length} (hdi : d ∈ (A.explore m n).holes[i])
    (hi : 2 ≤ (A.explore m n).holes[i].length) :
    ∃ (u : BMap), Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      ∃ (f : m.Dart → u.Dart), IsIso f (A.explore m n) (A.explore u n) ∧
      ∃ (d' : u.Dart) (i' : Fin (A.explore u n).holes.length) (l : List u.Dart),
        d' = across f d ∧ A.next u (A.explore u n) = some d' ∧ d' ∈ (A.explore u n).holes[i'] ∧
        after d' (A.explore u n).holes[i'] = u.edge d' :: l ∧
        (A.explore u n).holes[i'].length = (A.explore m n).holes[i].length := by
  let e := A.explore m n
  let c := e.holes[i]
  let j := c.idxOf d
  have hj : j < c.length := List.idxOf_lt_length_of_mem hdi
  have hdj : c[j] = d := by
    have hh := List.getElem?_idxOf hdi
    rw [List.getElem?_eq_getElem hj] at hh
    exact Option.some.inj hh
  have he := explore_reachable A m n
  have h := frontier_of_reachable (perimeter_pos m) he
  obtain ⟨u, hfin, hp, f, hf, hadj⟩ := exists_adjacent_completion he h i j hj
  let : Finite u.Dart := hfin
  let s := A.explore u n
  have hEq : s = imageState f e := replay_image A (perimeter_pos m) hf n le_rfl
  have hIso : IsIso f e s := hEq.symm ▸ hf.image_iso subset_rfl le_rfl h
  let d' := across f d
  have hd' : A.next u s = some d' := by
    rw [A.next_eq m u e s f he (explore_reachable A u n) hIso, hd, Option.map_some]
  have hlen : s.holes.length = e.holes.length := (same_hole_count ⟨f, hIso⟩).symm
  let i' := Fin.cast hlen.symm i
  have hc' : s.holes[i'] = c.map (across f) := by
    have hh := congrArg (fun l : List (List u.Dart) => l[i.val]?) hIso.holes
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < s.holes.length from i'.isLt)] at hh
    exact Option.some.inj hh
  have hadj' : after d c = c.get ⟨(j + 1) % c.length, Nat.mod_lt _ (by omega)⟩ ::
      (after d c).tail := by
    have hr : d :: after d c = c.rotate j := cons_after hdi
    have hlen : (after d c).length + 1 = c.length := by
      have hh := congrArg List.length hr
      rwa [List.length_cons, List.length_rotate] at hh
    have hpos : 0 < (after d c).length := by change 2 ≤ c.length at hi; omega
    have hh := congrArg (fun l : List m.Dart => l[1]?) hr
    rw [List.getElem?_eq_getElem (by simp only [List.length_cons]; omega),
      List.getElem?_eq_getElem (by rw [List.length_rotate]; change 2 ≤ c.length at hi; omega),
      List.getElem_rotate] at hh
    have hjnext : (j + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
    have hhead : (after d c)[0] = c[(j + 1) % c.length] := by
      simpa only [List.getElem_cons_succ, Nat.add_comm] using Option.some.inj hh
    cases hlist : after d c with
    | nil => simp [hlist] at hpos
    | cons a t =>
      simp only [hlist, List.getElem_cons_zero] at hhead
      simp only [List.tail_cons, List.get_eq_getElem, hhead]
  refine ⟨u, hfin, hp, f, hIso, d', i', (after d c).tail.map (across f), rfl, hd', ?_, ?_, ?_⟩
  · rw [hc']
    exact List.mem_map.mpr ⟨d, hdi, rfl⟩
  · rw [hc']
    have hm : after d' (c.map (across f)) = (after d c).map (across f) :=
      after_map_across hIso h.valid (List.getElem_mem i.isLt) hdi
    rw [hm]
    have hm' := congrArg (List.map (across f)) hadj'
    rw [List.map_cons] at hm'
    rw [hdj] at hadj
    exact hm'.trans (congrArg (fun x => x :: (after d c).tail.map (across f)) hadj.symm)
  · rw [hc', List.length_map]

set_option maxHeartbeats 300000 in
/-- A hole of half-perimeter one can realize a discovery of any prescribed
positive half-degree while preserving the previous exploration. -/
theorem exists_discovery_child_of_two (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n : ℕ) {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {i : Fin (A.explore m n).holes.length} (hdi : d ∈ (A.explore m n).holes[i])
    (hi : (A.explore m n).holes[i].length = 2) {k : ℕ} (hk : 0 < k) :
    ∃ (u : BMap), Finite u.Dart ∧ u.perimeter = m.perimeter ∧
      ∃ (f : m.Dart → u.Dart), IsIso f (A.explore m n) (A.explore u n) ∧
        ∃ i' : Fin (A.explore u n).holes.length,
          A.next u (A.explore u n) = some (across f d) ∧
          across f d ∈ (A.explore u n).holes[i'] ∧
          (A.explore u n).holes[i'].length = 2 ∧
          across f d ∉ (A.explore u n).sides ∧
          minimalPeriod u.face (across f d) = 2 * k := by
  let e := A.explore m n
  have he := explore_reachable A m n
  have h := frontier_of_reachable (perimeter_pos m) he
  let U : GlueData e :=
    { filling := fun j => if j = i then digonMap hk else (cutGlueData h).filling j
      perimeter := fun j => by
        by_cases hj : j = i
        · subst j
          rw [ite_eq_left rfl, digonMap_perimeter, hi]
        · rw [ite_eq_right hj, (cutGlueData h).perimeter] }
  have (j : Fin e.holes.length) : Finite (U.filling j).Dart := by
    change Finite ((if j = i then digonMap hk else (cutGlueData h).filling j) : BMap).Dart
    split_ifs <;> infer_instance
  let hp := U.glued_finitePlanar h he
  let u := U.gluedBMap h hp
  let f : m.Dart → u.Dart := U.embed h
  let g : m.Dart → u.Dart := across (T := m.toRootedMap) (T' := u.toRootedMap) f
  let s := A.explore u n
  have hfin : Finite u.Dart := hp.1
  let : Finite u.Dart := hfin
  have hEq : s = imageState f e := replay_image A (perimeter_pos m) (U.sideEmbedding h hp) n le_rfl
  have hIso : IsIso f e s := hEq.symm ▸ (U.sideEmbedding h hp).image_iso subset_rfl le_rfl h
  have hn := (congrArg List.length hIso.holes).trans (List.length_map _)
  let i' : Fin s.holes.length := Fin.cast hn.symm i
  have hc' : s.holes[i'] = (e.holes[i]).map g := by
    have H := congrArg (fun l : List (List u.Dart) => l[i.val]?) hIso.holes
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < s.holes.length from i'.isLt)] at H
    exact Option.some.inj H
  have hd' : A.next u s = some (across f d) := by
    rw [A.next_eq m u e s f he (explore_reachable A u n) hIso, hd, Option.map_some]
  have hmem : g d ∈ s.holes[i'] := by
    rw [hc']
    exact List.mem_map.mpr ⟨d, hdi, rfl⟩
  have hlen : s.holes[i'].length = 2 :=
    (congrArg List.length hc').trans ((List.length_map _).trans hi)
  have hz : g d ∈ (U.filling i).boundary.map (U.fillingEmbed h i) := by
    rw [U.fillingEmbed_boundary]
    exact List.mem_map.mpr ⟨d, hdi, rfl⟩
  obtain ⟨a, ha, haeq⟩ := List.mem_map.mp hz
  have hb := (boundary_mem (perimeter_pos (U.filling i)) a).mp ha
  have hU : U.filling i = digonMap hk := ite_eq_left rfl
  have hAux (M : BMap) (hM : M = digonMap hk) (b : M.Dart)
      (hb : M.leftFace (M.edge b) = M.externalFace) :
      M.leftFace b ≠ M.externalFace ∧ minimalPeriod M.face b = 2 * k := by
    subst M
    simpa only [(digonMap hk).edge_edge] using digonMap_boundary_opposite hk hb
  have hinner : (U.filling i).leftFace a ≠ (U.filling i).externalFace ∧
      minimalPeriod (U.filling i).face a = 2 * k := hAux _ hU a hb
  refine ⟨u, hfin, U.gluedBMap_perimeter h hp, f, hIso, i', hd', hmem, hlen, ?_, ?_⟩
  · intro hm
    obtain ⟨b, hb', hbEq⟩ := hIso.bijOn.surjOn hm
    change U.embed h b = g d at hbEq
    rw [← haeq, U.embed_of_mem h hb'] at hbEq
    change Sum.inl _ = U.dartEquiv h (.inr ⟨i, a⟩) at hbEq
    rw [U.dartEquiv_inner h i ⟨a, hinner.1⟩] at hbEq
    cases hbEq
  · have H (j : ℕ) : U.fillingEmbed h i (((U.filling i).face)^[j] a) =
        u.face^[j] (U.fillingEmbed h i a) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        apply U.fillingEmbed_face
        simpa only [← Equiv.Perm.coe_pow, face_pow_leftFace] using hinner.1
    have H' (j : ℕ) : IsPeriodicPt u.face j (across f d) ↔ IsPeriodicPt (U.filling i).face j a := by
      change IsPeriodicPt u.face j (g d) ↔ _
      rw [← haeq]
      change _ = _ ↔ _ = _
      rw [← H, (U.fillingEmbed_injective h i).eq_iff]
    rw [← hinner.2]
    exact Nat.dvd_antisymm
      (((H' _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd)
      (((H' _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd)

end GrowthFragmentationMartingales.InfBoltzmann
