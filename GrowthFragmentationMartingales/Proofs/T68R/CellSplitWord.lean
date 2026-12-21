/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthWordStability
public import Mathlib.Data.List.Perm.Basic

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

private theorem foldl_birth_move_front (w : Ulam) (l r : List Ulam)
    (h : ∀ u ∈ l, ∀ f, extendBirthAddress (extendBirthAddress f u) w =
      extendBirthAddress (extendBirthAddress f w) u)
    (f : Ulam → List Bool) :
    (l ++ w :: r).foldl extendBirthAddress f =
      (w :: (l ++ r)).foldl extendBirthAddress f := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    simp only [List.cons_append, List.foldl_cons]
    rw [ih (fun v hv => h v (List.mem_cons_of_mem u hv)) (extendBirthAddress f u),
      List.foldl_cons, h u (List.mem_cons_self ..)]

/-- A chronological fold is invariant under reordering simultaneous
births whenever their address updates commute. -/
theorem foldl_extendBirthAddress_eq_of_chronological_perm
    {T : Type*} [PartialOrder T] (date : Ulam → T) {l r : List Ulam}
    (hp : l.Perm r)
    (hl : l.Pairwise (fun u v => date u ≤ date v))
    (hr : r.Pairwise (fun u v => date u ≤ date v))
    (hcomm : ∀ u ∈ l, ∀ v ∈ l, date u = date v → ∀ f,
      extendBirthAddress (extendBirthAddress f u) v =
        extendBirthAddress (extendBirthAddress f v) u)
    (f : Ulam → List Bool) :
    l.foldl extendBirthAddress f = r.foldl extendBirthAddress f := by
  induction l generalizing r f with
  | nil => rw [List.perm_nil.mp hp.symm]
  | cons w l ih =>
    have hw : w ∈ r := hp.mem_iff.mp (List.mem_cons_self ..)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hw
    have H (u : Ulam) (hu : u ∈ pre) : u ∈ w :: l :=
      hp.mem_iff.mpr (List.mem_append_left _ hu)
    have hpre (u : Ulam) (hu : u ∈ pre) : date u = date w := by
      have h₁ := (List.pairwise_append.mp hr).2.2 u hu w (List.mem_cons_self ..)
      have h₂ : date w ≤ date u := by
        rcases List.mem_cons.mp (H u hu) with he | hmem
        · rw [he]
        · exact (List.pairwise_cons.mp hl).1 u hmem
      exact le_antisymm h₁ h₂
    have hp' : l.Perm (pre ++ post) :=
      List.Perm.cons_inv (hp.trans (List.perm_middle (a := w)))
    have hr' : (pre ++ post).Pairwise (fun u v => date u ≤ date v) :=
      List.pairwise_append.mpr ⟨(List.pairwise_append.mp hr).1,
        (List.pairwise_cons.mp (List.pairwise_append.mp hr).2.1).2,
        fun u hu v hv => (List.pairwise_append.mp hr).2.2 u hu v (List.mem_cons_of_mem w hv)⟩
    rw [foldl_birth_move_front w pre post
      (fun u hu => hcomm u (H u hu) w (List.mem_cons_self ..) (hpre u hu))]
    exact ih hp' (List.pairwise_cons.mp hl).2 hr'
      (fun u hu v hv => hcomm u (List.mem_cons_of_mem w hu) v (List.mem_cons_of_mem w hv)) _

/-- Relabeling the occupied labels of a birth word by an injective map
that preserves each parent preserves the folded binary addresses. -/
theorem foldl_extendBirthAddress_map_reindex
    {e : Ulam → Ulam} {S : Set Ulam} (he : InjOn e S) (l : List Ulam)
    (hn : [] ∉ l) (hl : ∀ u ∈ l, u ∈ S)
    (hp : ∀ i u, i :: u ∈ l → u ∈ S ∧ ∃ j, e (i :: u) = j :: e u)
    {f g : Ulam → List Bool} (hfg : ∀ u ∈ S, f (e u) = g u) {v : Ulam} (hv : v ∈ S) :
    (l.map e).foldl extendBirthAddress f (e v) = l.foldl extendBirthAddress g v := by
  induction l generalizing f g with
  | nil => exact hfg v hv
  | cons w l ih =>
    cases w with
    | nil => exact (hn (List.mem_cons_self ..)).elim
    | cons i u =>
      obtain ⟨hu, j, hj⟩ := hp i u (List.mem_cons_self ..)
      have hi := hl (i :: u) (List.mem_cons_self ..)
      simp only [List.map_cons, List.foldl_cons]
      apply ih (fun h => hn (List.mem_cons_of_mem _ h))
        (fun k hk => hl k (List.mem_cons_of_mem _ hk))
        (fun k a ha => hp k a (List.mem_cons_of_mem _ ha))
      intro a ha
      rw [hj]
      simp only [extendBirthAddress, ← hj, he.eq_iff ha hu, he.eq_iff ha hi, hfg u hu, hfg a ha]

/-- At one finite birth date the address updates commute. Distinct
children at the same date have distinct parents and neither is the
parent of the other. -/
theorem extendBirthAddress_comm_of_same_birthTime
    {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {u v : Ulam} (hu : u ≠ []) (hv : v ≠ [])
    {t : ℝ≥0} (ht : birthTime α x y ζ u ≤ t)
    (he : birthTime α x y ζ u = birthTime α x y ζ v) (f : Ulam → List Bool) :
    extendBirthAddress (extendBirthAddress f u) v =
      extendBirthAddress (extendBirthAddress f v) u := by
  by_cases h : u = v
  · rw [h]
  obtain ⟨i, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil hv
  have ht' : birthTime α x y ζ (j :: v) ≤ t := he ▸ ht
  have hu' := birthTime_parent_lt ht
  have hv' := birthTime_parent_lt ht'
  apply extendBirthAddress_comm_of_disjoint f _ _ _ h
  · intro huv
    subst v
    change birthTime α x y ζ u + negJumpTime (cell α x y ζ u) i =
      birthTime α x y ζ u + negJumpTime (cell α x y ζ u) j at he
    have huFin := ne_top_of_le_ne_top ENNReal.coe_ne_top (hu'.le.trans ht)
    have hiFin : negJumpTime (cell α x y ζ u) i ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top
        ((show negJumpTime (cell α x y ζ u) i ≤ birthTime α x y ζ (i :: u) from le_add_self).trans ht)
    exact h (congrArg (· :: u) (N6.rank_eq_of_time_eq hiFin ((ENNReal.add_right_inj huFin).mp he)))
  · intro huv
    exact (ne_of_lt hu') ((congrArg (birthTime α x y ζ) huv).trans he.symm)
  · intro huv
    exact (ne_of_lt hv') ((congrArg (birthTime α x y ζ) huv).trans he)

/-- The chronological readout on one side of the first split agrees
with the restarted readout after removing that side's first bit.
The label injection can reindex later births of the mother. -/
theorem cellBinaryReadout_at_first_split_branch
    {α x x' b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {t s : ℝ≥0} {j : ℕ} {l : List Ulam} (bit : Bool)
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hword : retainedBirthHistory α x b y ζ t = [j] :: l)
    {e : Ulam → Ulam} (he : InjOn e (↑(bornLabels α x' b Y L s) : Set Ulam))
    (hroot : e [] = if bit then [j] else [])
    (hparent : ∀ i u, i :: u ∈ retainedBirthHistory α x' b Y L s →
      u ∈ bornLabels α x' b Y L s ∧ ∃ k, e (i :: u) = k :: e u)
    (hborn : ∀ u ∈ bornLabels α x' b Y L s, e u ∈ bornLabels α x b y ζ t)
    (hbit : ∀ u ∈ bornLabels α x' b Y L s, decide ([j] <:+ e u) = bit)
    (honto : ∀ u ∈ bornLabels α x b y ζ t, decide ([j] <:+ u) = bit →
      ∃ v ∈ bornLabels α x' b Y L s, e v = u)
    (hdate : ∀ u ∈ retainedBirthHistory α x' b Y L s,
      birthTime α x y ζ (e u) = (t - s : ℝ≥0) + birthTime α x' Y L u)
    (hsize : ∀ u ∈ bornLabels α x' b Y L s,
      retainedCellAt α x b y ζ t (e u) = retainedCellAt α x' b Y L s u)
    (a : List Bool) :
    cellBinaryReadout α x b y ζ t (bit :: a) = cellBinaryReadout α x' b Y L s a := by
  classical
  let R := retainedBirthHistory α x' b Y L s
  let S := l.filter fun u => decide ([j] <:+ u) == bit
  have hn := retainedBirthHistory_nodup α x b y ζ t
  rw [hword, List.nodup_cons] at hn
  have hnil : [] ∉ l := fun h =>
    ((mem_retainedBirthHistory hfin []).mp (hword.symm ▸ List.mem_cons_of_mem [j] h)).1 rfl
  have hRnil : [] ∉ R := by
    by_cases hr : (retainedBirths α x' b Y L s).Finite
    · exact fun h => ((mem_retainedBirthHistory hr []).mp h).1 rfl
    · simp [R, retainedBirthHistory_eq_nil_of_not_finite hr]
  have hsuf (u : Ulam) : u ∈ S ↔ u ∈ l ∧ decide ([j] <:+ u) = bit := by
    simp [S]
  have hf u : u ∈ bornLabels α x b y ζ t ↔ u = [] ∨ u = [j] ∨ u ∈ l := by
    simp [bornLabels, hword]
  have hf' u : u ∈ bornLabels α x' b Y L s ↔ u = [] ∨ u ∈ R := by
    simp [bornLabels, R]
  have heroot : e [] ∉ l := by
    cases bit <;> simp [hroot, hnil, hn.1]
  have hRmem (u : Ulam) (hu : u ∈ R) : u ∈ bornLabels α x' b Y L s :=
    (hf' u).mpr (Or.inr hu)
  have hRootBorn : [] ∈ bornLabels α x' b Y L s := (hf' []).mpr (Or.inl rfl)
  have hInj {u : Ulam} (hu : u ∈ R) (h : e u = e []) : u = [] := he (hRmem u hu) hRootBorn h
  have hnR : (R.map e).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (retainedBirthHistory_nodup ..)).imp_of_mem
      (fun hu hv h hEq => h (he (hRmem _ hu) (hRmem _ hv) hEq))
  have hperm : S.Perm (R.map e) := by
    refine (List.perm_ext_iff_of_nodup (hn.2.filter _) hnR).mpr ?_
    intro u
    constructor
    · intro hu
      obtain ⟨hl, hb⟩ := (hsuf u).mp hu
      have hv := (hf u).mpr (Or.inr (Or.inr hl))
      obtain ⟨v, hV, rfl⟩ := honto u hv hb
      rcases (hf' v).mp hV with he' | hv'
      · exact (heroot (he' ▸ hl)).elim
      · exact List.mem_map.mpr ⟨v, hv', rfl⟩
    · rintro hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hb := (hf' v).mpr (Or.inr hv)
      refine (hsuf _).mpr ⟨?_, hbit v hb⟩
      rcases (hf _).mp (hborn v hb) with h | h | h
      · cases hb' : bit
        · have h₀ : e [] = [] := by simpa only [hb', Bool.false_eq_true, ite_false] using hroot
          exact (hRnil ((hInj hv (h.trans h₀.symm)) ▸ hv)).elim
        · have H := hbit v hb
          simp [h, hb'] at H
      · cases hb' : bit
        · have H := hbit v hb
          simp [h, hb'] at H
        · have h₁ : e [] = [j] := by simpa only [hb', ite_true] using hroot
          exact (hRnil ((hInj hv (h.trans h₁.symm)) ▸ hv)).elim
      · exact h
  have hchron : (retainedBirthHistory α x b y ζ t).Pairwise
      (fun u v => birthTime α x y ζ u ≤ birthTime α x y ζ v) :=
    (retainedBirthHistory_pairwise ..).imp (fun h => Prod.Lex.monotone_fst_ofLex h)
  rw [hword, List.pairwise_cons] at hchron
  have hchron' : R.Pairwise (fun u v => birthTime α x' Y L u ≤ birthTime α x' Y L v) :=
    (retainedBirthHistory_pairwise ..).imp (fun h => Prod.Lex.monotone_fst_ofLex h)
  have hchronmap : (R.map e).Pairwise (fun u v => birthTime α x y ζ u ≤ birthTime α x y ζ v) := by
    rw [List.pairwise_map]
    exact hchron'.imp_of_mem fun hu hv h => by rw [hdate _ hu, hdate _ hv]; exact add_le_add_right h _
  have hfold : S.foldl extendBirthAddress (fun _ => []) =
      (R.map e).foldl extendBirthAddress (fun _ => []) := by
    apply foldl_extendBirthAddress_eq_of_chronological_perm (birthTime α x y ζ)
      hperm (hchron.2.filter _) hchronmap
    intro u hu v hv hd f
    have hu' := (mem_retainedBirthHistory hfin u).mp
      (hword.symm ▸ List.mem_cons_of_mem [j] ((hsuf u).mp hu).1)
    have hv' := (mem_retainedBirthHistory hfin v).mp
      (hword.symm ▸ List.mem_cons_of_mem [j] ((hsuf v).mp hv).1)
    exact extendBirthAddress_comm_of_same_birthTime hu'.1 hv'.1 hu'.2.1 hd f
  have haddr (u : Ulam) (hu : u ∈ bornLabels α x' b Y L s) :
      cellBirthAddress α x b y ζ t (e u) = bit :: cellBirthAddress α x' b Y L s u := by
    have H := cellBirthAddress_at_first_split_filter hfin hword bit
      (by simpa only [bornLabels, hword] using hborn u hu) (hbit u hu)
    rw [H]
    change bit :: S.foldl extendBirthAddress (fun _ => []) (e u) =
      bit :: R.foldl extendBirthAddress (fun _ => []) u
    rw [hfold, foldl_extendBirthAddress_map_reindex he R hRnil hRmem hparent (fun _ _ => rfl) hu]
  by_cases ha : ∃ u : bornLabels α x' b Y L s, cellBirthAddress α x' b Y L s u.val = a
  · obtain ⟨u, rfl⟩ := ha
    rw [← haddr u.val u.property,
      cellBinaryReadout_at_address α x b y ζ t ⟨e u.val, hborn u.val u.property⟩,
      cellBinaryReadout_at_address]
    exact hsize u.val u.property
  · have ha' : ¬ ∃ u : bornLabels α x b y ζ t, cellBirthAddress α x b y ζ t u.val = bit :: a := by
      rintro ⟨u, hu⟩
      have hbit' : decide ([j] <:+ u.val) = bit := by
        have H := cellBirthAddress_at_first_split_filter hfin hword (decide ([j] <:+ u.val))
          (by simpa only [bornLabels, hword] using u.property) rfl
        exact (List.cons.inj (H.symm.trans hu)).1
      obtain ⟨v, hV, hv⟩ := honto u.val u.property hbit'
      exact ha ⟨⟨v, hV⟩, (List.cons.inj ((haddr v hV).symm.trans (hv ▸ hu))).2⟩
    rw [cellBinaryReadout, dite_eq_right ha', cellBinaryReadout, dite_eq_right ha]

/-- The actual daughter occupies the `true` branch at every age,
with its fresh cell-system readout in the original mass units. -/
theorem cellBinaryReadout_at_first_split_daughter
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {s : ℝ≥0} {j : ℕ} {l : List Ulam} :
    let τ := (birthTime α x y ζ [j]).toNNReal
    let t := τ + s
    (retainedBirths α x b y ζ t).Finite →
    retainedBirthHistory α x b y ζ t = [j] :: l →
    ∀ a : List Bool, cellBinaryReadout α x b y ζ t (true :: a) =
      cellBinaryReadout α (N6.initialSize α x y ζ [j]) b
        (fun u => y (u ++ [j])) (fun u => ζ (u ++ [j])) s a := by
  intro τ t hfin hword a
  let e (u : Ulam) := u ++ [j]
  let x' := N6.initialSize α x y ζ [j]
  let Y (u : Ulam) := y (e u)
  let L (u : Ulam) := ζ (e u)
  have he : Function.Injective e := fun _ _ h => List.append_cancel_right h
  have H := (mem_retainedBirthHistory hfin [j]).mp (hword.symm ▸ List.mem_cons_self ..)
  have hτ : birthTime α x y ζ [j] ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top H.2.1
  have hret := H.2.2
  have hsub {u : Ulam} (hu : u ≠ []) :
      e u ∈ retainedBirths α x b y ζ t ↔ u ∈ retainedBirths α x' b Y L s :=
    mem_retainedBirths_subtree_iff α x b y ζ [j] u s hu hτ hret
  have hfR : (retainedBirths α x' b Y L s).Finite := by
    refine (hfin.preimage he.injOn).subset fun u hu => ?_
    exact (hsub hu.1).mpr hu
  have hborn (u : Ulam) : u ∈ bornLabels α x' b Y L s ↔ e u ∈ bornLabels α x b y ζ t := by
    by_cases hn : u = []
    · subst u
      simp only [bornLabels, Finset.mem_insert, true_or, e, List.nil_append, List.cons_ne_nil,
        false_or, List.mem_toFinset, hword, List.mem_cons, true_or]
    · have hne : e u ≠ [] := by simp [e]
      simp only [bornLabels, Finset.mem_insert, hn, hne, false_or, List.mem_toFinset,
        mem_retainedBirthHistory hfR, mem_retainedBirthHistory hfin]
      exact (hsub hn).symm
  refine cellBinaryReadout_at_first_split_branch true hfin hword (e := e) he.injOn rfl
    (fun i u hu => ⟨?_, i, rfl⟩) (fun u hu => (hborn u).mp hu) ?_ ?_ ?_ ?_ a
  · exact mem_bornLabels_parent hfR hu
  · intro u _
    exact decide_eq_true (show [j] <:+ e u from ⟨u, rfl⟩)
  · intro u hu hb
    have H : [j] <:+ u := of_decide_eq_true hb
    obtain ⟨v, rfl⟩ := H
    exact ⟨v, (hborn v).mpr hu, rfl⟩
  · intro u _
    rw [show t - s = τ from add_tsub_cancel_right τ s, ENNReal.coe_toNNReal hτ]
    exact N6.birthTime_subtree α x y ζ [j] u
  · intro u _
    exact retainedCellAt_subtree α x b y ζ [j] u s hτ hret

end GrowthFragmentationMartingales.T68R
