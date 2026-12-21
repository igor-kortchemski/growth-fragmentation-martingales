/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartScaling
public import GrowthFragmentationMartingales.Proofs.T68R.CellReadoutMeasurable

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

private theorem eventually_prefix_survival_of_cutoffs {g : Path} (hg : IsCadlag g)
    {b : ℝ} (hreg : b ∉ rationalPrefixInfima g) {s : ℝ≥0} (hs : b ≠ g s)
    {b' : ℕ → ℝ} (hb' : Tendsto b' atTop (𝓝 b)) :
    ∀ᶠ n in atTop, (∀ t ≤ s, b' n < g t) ↔ ∀ t ≤ s, b < g t := by
  rcases prefix_gap_of_not_mem_rationalPrefixInfima hg hreg hs.symm with ⟨η, hη, hkeep⟩ | ⟨t, ht, hlow⟩
  · filter_upwards [hb'.eventually_lt_const (lt_add_of_pos_right b hη)] with n hn
    exact iff_of_true (fun t ht => hn.trans_le (hkeep t ht))
      (fun t ht => (lt_add_of_pos_right b hη).trans_le (hkeep t ht))
  · filter_upwards [hb'.eventually_const_lt hlow] with n hn
    exact iff_of_false (fun h => hn.not_ge (h t ht).le) (fun h => hlow.asymm (h t ht))

/-- Moving cutoffs preserve inherited retention at a fixed age when
all prefix tests, including the ancestor's test at birth, are regular. -/
theorem eventually_cellRetainedAtAge_of_cutoffs
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hcad : ∀ u, IsCadlag (cell α x y ζ u))
    (hreg : ∀ u, b ∉ rationalPrefixInfima (cell α x y ζ u))
    (hbirth : ∀ u j, b ≠ cell α x y ζ u (negJumpTime (cell α x y ζ u) j).toNNReal)
    {b' : ℕ → ℝ} (hb' : Tendsto b' atTop (𝓝 b))
    (u : Ulam) {s : ℝ≥0} (hs : b ≠ cell α x y ζ u s) :
    ∀ᶠ n in atTop, cellRetainedAtAge α x y ζ (b' n) u s ↔ cellRetainedAtAge α x y ζ b u s := by
  induction u generalizing s with
  | nil => exact eventually_prefix_survival_of_cutoffs (hcad []) (hreg []) hs hb'
  | cons j u ih =>
    filter_upwards [eventually_prefix_survival_of_cutoffs (hcad (j :: u)) (hreg (j :: u)) hs hb',
      ih (hbirth u j)] with n h hn
    exact and_congr h hn

private theorem retainedBirths_mono_cutoff {α x a b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (h : a ≤ b) :
    retainedBirths α x b y ζ t ⊆ retainedBirths α x a y ζ t := by
  have H (u : Ulam) (s : ℝ≥0) :
      cellRetainedAtAge α x y ζ b u s → cellRetainedAtAge α x y ζ a u s := by
    induction u generalizing s with
    | nil => exact fun hu t ht => h.trans_lt (hu t ht)
    | cons j u ih => exact fun hu => ⟨fun t ht => h.trans_lt (hu.1 t ht), ih _ hu.2⟩
  exact fun u hu => ⟨hu.1, hu.2.1, H u 0 hu.2.2⟩

/-- On each bounded time window the retained birth word is unchanged
eventually as the inherited cutoff converges. The lower cutoff supplies
one finite set of candidate births for the whole window. -/
theorem eventually_retainedBirthHistory_eq_on_compact_of_cutoffs
    {α x b b₀ : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hb₀ : b₀ < b)
    (hcad : ∀ u, IsCadlag (cell α x y ζ u))
    (hreg : ∀ u, b ∉ rationalPrefixInfima (cell α x y ζ u))
    (hbirth : ∀ u j, b ≠ cell α x y ζ u (negJumpTime (cell α x y ζ u) j).toNNReal)
    (hinitial : ∀ u, b ≠ cell α x y ζ u 0)
    {b' : ℕ → ℝ} (hb' : Tendsto b' atTop (𝓝 b)) (T : ℝ≥0)
    (hfin : (retainedBirths α x b₀ y ζ T).Finite) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      retainedBirthHistory α x (b' n) y ζ t = retainedBirthHistory α x b y ζ t := by
  let S := retainedBirths α x b₀ y ζ T
  have H : ∀ᶠ n in atTop, ∀ u ∈ S,
      cellRetainedAtAge α x y ζ (b' n) u 0 ↔ cellRetainedAtAge α x y ζ b u 0 :=
    (eventually_all_finite hfin).mpr fun u _ =>
      eventually_cellRetainedAtAge_of_cutoffs hcad hreg hbirth hb' u (hinitial u)
  have htime {d : ℝ} {t : ℝ≥0} (ht : t ≤ T) :
      retainedBirths α x d y ζ t ⊆ retainedBirths α x d y ζ T :=
    fun u hu => ⟨hu.1, hu.2.1.trans (ENNReal.coe_le_coe.mpr ht), hu.2.2⟩
  filter_upwards [H, hb'.eventually_const_lt hb₀] with n hn hlo t ht
  have hl : retainedBirths α x (b' n) y ζ t ⊆ S :=
    (htime ht).trans (retainedBirths_mono_cutoff hlo.le)
  have hr : retainedBirths α x b y ζ t ⊆ S :=
    (htime ht).trans (retainedBirths_mono_cutoff hb₀.le)
  have he : retainedBirths α x (b' n) y ζ t = retainedBirths α x b y ζ t := by
    ext u
    exact ⟨fun h => ⟨h.1, h.2.1, (hn u (hl h)).mp h.2.2⟩,
      fun h => ⟨h.1, h.2.1, (hn u (hr h)).mpr h.2.2⟩⟩
  apply eq_retainedBirthHistory_of_spec (hfin.subset hr) _
    (retainedBirthHistory_nodup ..) (retainedBirthHistory_pairwise ..)
  intro u
  rw [mem_retainedBirthHistory (hfin.subset hl), he]

/-- The extra cutoff tests at ancestral birth ages also exclude only
countably many deterministic cutoff levels. -/
theorem exists_countable_bad_birth_age_cutoffs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α x : ℝ) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∉ B, ∀ᵐ w ∂μ, ∀ u j,
      b ≠ cell α x (ξ w) (ζ w) u (negJumpTime (cell α x (ξ w) (ζ w) u) j).toNNReal := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let f (u : Ulam) (j : ℕ) (w : Ω) :=
    cell α x (ξ w) (ζ w) u (negJumpTime (cell α x (ξ w) (ζ w) u) j).toNNReal
  let B := ⋃ u : Ulam, ⋃ j : ℕ, {b : ℝ | 0 < μ {w | f u j w = b}}
  have hm (u : Ulam) (j : ℕ) : Measurable (f u j) :=
    (measurable_cell_age_eval hξ α x u).comp
      (measurable_id.prodMk ((measurable_cell_negJumpTime hξ α x u j).ennreal_toNNReal))
  refine ⟨B, countable_iUnion fun u => countable_iUnion fun j =>
    Measure.countable_meas_level_set_pos (hm u j), ?_⟩
  intro b hb
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro j
  have H : μ {w | f u j w = b} = 0 := nonpos_iff_eq_zero.mp <|
    not_lt.mp fun hp => hb (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨j, hp⟩⟩)
  exact (measure_eq_zero_iff_ae_notMem.mp H).mono fun w hw => Ne.symm hw

/-- Births at two different parents can be interchanged when neither
newborn is the other parent. Each operation reads and extends its
own parent's current binary address. -/
theorem extendBirthAddress_comm_of_disjoint
    (f : Ulam → List Bool) {u v : Ulam} {i j : ℕ}
    (huv : u ≠ v) (hui : u ≠ j :: v) (hvi : v ≠ i :: u)
    (hchild : i :: u ≠ j :: v) :
    extendBirthAddress (extendBirthAddress f (i :: u)) (j :: v) =
      extendBirthAddress (extendBirthAddress f (j :: v)) (i :: u) := by
  funext w
  have hu : i :: u ≠ u := fun h => by have H := congrArg List.length h; simp at H
  have hv : j :: v ≠ v := fun h => by have H := congrArg List.length h; simp at H
  by_cases h₁ : w = u
  · subst w
    simp [extendBirthAddress, huv, hui]
  by_cases h₂ : w = i :: u
  · subst w
    simp [extendBirthAddress, hvi.symm, hchild, hu, huv, hui]
  by_cases h₃ : w = v
  · subst w
    simp [extendBirthAddress, huv.symm, hvi]
  by_cases h₄ : w = j :: v
  · subst w
    simp [extendBirthAddress, hui.symm, hchild.symm, hv, huv.symm, hvi]
  simp [extendBirthAddress, h₁, h₂, h₃, h₄]

/-- Reading addresses on one side of a split needs only the births
on that side. The word may interleave events from the other side. -/
theorem foldl_extendBirthAddress_eq_filter_on_subtree
    (S : Set Ulam) [DecidablePred (· ∈ S)] (l : List Ulam)
    (hS : ∀ i u, i :: u ∈ l → (i :: u ∈ S ↔ u ∈ S))
    {f g : Ulam → List Bool} (hfg : ∀ u ∈ S, f u = g u) {v : Ulam} (hv : v ∈ S) :
    l.foldl extendBirthAddress f v =
      (l.filter fun u => decide (u ∈ S)).foldl extendBirthAddress g v := by
  induction l generalizing f g with
  | nil => exact hfg v hv
  | cons w l ih =>
    have htail i u (hu : i :: u ∈ l) := hS i u (List.mem_cons_of_mem _ hu)
    cases w with
    | nil =>
      have hnil (a : Ulam → List Bool) : extendBirthAddress a [] = a := funext fun _ => rfl
      by_cases h : ([] : Ulam) ∈ S
      · simpa only [List.foldl_cons, List.filter_cons, decide_eq_true_eq, ite_eq_left h, hnil]
          using ih htail hfg
      · simpa only [List.foldl_cons, List.filter_cons, decide_eq_true_eq, ite_eq_right h, hnil]
          using ih htail hfg
    | cons i u =>
      have h := hS i u (List.mem_cons_self ..)
      by_cases hu : i :: u ∈ S
      · simp only [List.foldl_cons, List.filter_cons, decide_eq_true_eq, ite_eq_left hu]
        apply ih htail
        intro w hw
        by_cases H₁ : w = u <;> by_cases H₂ : w = i :: u <;>
          simp [extendBirthAddress, H₁, H₂, hfg u (h.mp hu), hfg w hw]
      · simp only [List.foldl_cons, List.filter_cons, decide_eq_true_eq, ite_eq_right hu]
        apply ih htail
        intro w hw
        have H₁ : w ≠ u := fun H => hu (h.mpr (H ▸ hw))
        have H₂ : w ≠ i :: u := fun H => hu (H ▸ hw)
        simpa [extendBirthAddress, H₁, H₂] using hfg w hw

/-- After a daughter's own birth, any subsequent birth in her
genealogical subtree has its parent in that subtree. -/
theorem daughter_suffix_cons_iff {daughter parent : Ulam} {i : ℕ}
    (hne : i :: parent ≠ daughter) :
    daughter <:+ i :: parent ↔ daughter <:+ parent := by
  constructor
  · rintro ⟨pref, h⟩
    cases pref with
    | nil => exact (hne h.symm).elim
    | cons j pref => exact ⟨pref, (List.cons.inj h).2⟩
  · rintro ⟨pref, h⟩
    exact ⟨i :: pref, congrArg (i :: ·) h⟩

/-- After the first daughter has been inserted, addresses in either
child branch can be read from its own subsequence of the birth word. -/
theorem foldl_extendBirthAddress_eq_filter_first_daughter
    (daughter : Ulam) (l : List Ulam) (hnew : daughter ∉ l) (f : Ulam → List Bool)
    (b : Bool) {v : Ulam} (hv : decide (daughter <:+ v) = b) :
    l.foldl extendBirthAddress f v =
      (l.filter fun u => decide (daughter <:+ u) == b).foldl extendBirthAddress f v := by
  classical
  let S : Set Ulam := {u | decide (daughter <:+ u) = b}
  have hw (i : ℕ) (u : Ulam) (hu : i :: u ∈ l) : i :: u ∈ S ↔ u ∈ S := by
    have H := daughter_suffix_cons_iff (fun (he : i :: u = daughter) => hnew (he ▸ hu))
    change (decide (daughter <:+ i :: u) = b) ↔ (decide (daughter <:+ u) = b)
    rw [Bool.decide_congr H]
  have H := foldl_extendBirthAddress_eq_filter_on_subtree S l hw (f := f) (g := f) (fun _ _ => rfl) (v := v) hv
  have he : (fun u => decide (u ∈ S)) = fun u => decide (daughter <:+ u) == b := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp [S]
  rwa [he] at H

end GrowthFragmentationMartingales.T68R
