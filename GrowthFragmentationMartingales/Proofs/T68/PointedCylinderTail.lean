/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedGlobalHistory
public import GrowthFragmentationMartingales.Proofs.P66.PointedWatch
public import GrowthFragmentationMartingales.Proofs.ExistsInfiniteBoltzmann

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.P66 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

def EntersLow {A : EdgePeelingAlgorithm} {ℓ : ℕ} (z : ℝ)
    (a : MarkedGlobalHistory A ℓ) : Prop :=
  (a.halfPerim a.1 : ℝ) ≤ z ∧ ∀ j < a.1, z < a.halfPerim j

def ReturnsHigh {A : EdgePeelingAlgorithm} {ℓ : ℕ} (z y : ℝ)
    (a : MarkedGlobalHistory A ℓ) : Prop :=
  ∃ i ≤ a.1, (a.halfPerim i : ℝ) ≤ z ∧ (∀ j < i, z < a.halfPerim j) ∧
    y ≤ a.halfPerim a.1 ∧ ∀ j, i ≤ j → j < a.1 → (a.halfPerim j : ℝ) < y

private theorem low_time_eq {A : EdgePeelingAlgorithm} {ℓ : ℕ} {a b : MarkedGlobalHistory A ℓ}
    {z : ℝ} (ha : EntersLow z a) (hb : EntersLow z b)
    (h : ∀ i ≤ a.1, i ≤ b.1 → a.halfPerim i = b.halfPerim i) : a.1 = b.1 := by
  rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
  · exact (not_lt_of_ge ((h _ le_rfl hlt.le) ▸ ha.1) (hb.2 _ hlt)).elim
  · exact he
  · exact (not_lt_of_ge ((h _ hgt.le le_rfl).symm ▸ hb.1) (ha.2 _ hgt)).elim

private theorem high_time_eq {A : EdgePeelingAlgorithm} {ℓ : ℕ} {a b : MarkedGlobalHistory A ℓ}
    {z y : ℝ} (ha : ReturnsHigh z y a) (hb : ReturnsHigh z y b)
    (h : ∀ i ≤ a.1, i ≤ b.1 → a.halfPerim i = b.halfPerim i) : a.1 = b.1 := by
  obtain ⟨i,hi,hil,hif,hah,haf⟩ := ha
  obtain ⟨j,hj,hjl,hjf,hbh,hbf⟩ := hb
  have he : i = j := by
    rcases lt_trichotomy i j with hij | he | hji
    · exact (not_lt_of_ge ((h _ hi (hij.le.trans hj)) ▸ hil) (hjf _ hij)).elim
    · exact he
    · exact (not_lt_of_ge ((h _ (hji.le.trans hi) hj).symm ▸ hjl) (hif _ hji)).elim
  subst j
  rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
  · exact (not_lt_of_ge ((h _ le_rfl hlt.le) ▸ hah) (hbf _ hi hlt)).elim
  · exact he
  · exact (not_lt_of_ge ((h _ hgt.le le_rfl).symm ▸ hbh) (haf _ hj hgt)).elim

/-- The measured union of first high-return cylinders is bounded by the
ratio of the low and high thresholds under the pointed law. -/
theorem measure_pointed_return_cylinders_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {U : Measure BMap} (hU : IsInfiniteBoltzmann q ℓ U)
    {z y : ℝ} (hy : 0 < y) :
    pointedBoltzmannLaw q ℓ (⋃ a : {a : MarkedGlobalHistory A ℓ // ReturnsHigh z y a}, a.val.pointed) ≤
      ENNReal.ofReal (z/y) := by
  let I := MarkedGlobalHistory A ℓ
  let : Countable I := infiniteWatchIndex_countable A ℓ
  let μ := pointedBoltzmannLaw q ℓ
  let G := {u | InfiniteWatchGood A ℓ u}
  let F := {w : PMap | Finite w.map.Dart}
  let L := {a : I // EntersLow z a}
  let H := {a : I // ReturnsHigh z y a}
  let PU (a : I) := a.pointed ∩ F
  let UU (a : I) := a.infinite ∩ G
  have hP (a : I) : μ (PU a) = μ a.pointed := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with w hw
    exact propext ⟨fun h => h.1,fun h => ⟨h,hw⟩⟩
  have hU' (a : I) : U (UU a) = U a.infinite := by
    apply measure_congr
    filter_upwards [ae_infiniteWatchGood hq A hℓ hU] with u hu
    exact propext ⟨fun h => h.1,fun h => ⟨h,hu⟩⟩
  have hUnull (a : I) : NullMeasurableSet (UU a) U :=
    (nullMeasurableSet_infiniteMarkedCylinder A a.1 hq a.perimeter hU a.slot).congr (by
      filter_upwards [ae_infiniteWatchGood hq A hℓ hU] with u hu
      exact propext ⟨fun h => ⟨h,hu⟩,fun h => h.1⟩)
  have hratio (a : I) : U (UU a) = ENNReal.ofReal ((a.halfPerim a.1 : ℝ)/ℓ) * μ (PU a) := by
    rw [hU',hP,a.halfPerim_terminal]
    exact measure_infiniteMarkedCylinder_eq_pointed_mul hq A a.perimeter hU a.slot
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hL : U (⋃ a : L, UU a.val) ≤ ENNReal.ofReal (z/ℓ) * μ (⋃ a : L, PU a.val) := by
    refine measure_iUnion_le_mul_of_paired_cylinders (fun a : L => UU a.val) (fun a => PU a.val)
      (fun a => MeasurableSet.nullMeasurableSet trivial) (fun a b => ?_) (fun a => ?_)
    · by_cases hd : Disjoint (PU a.val) (PU b.val)
      · exact Or.inr hd
      · obtain ⟨w,ha,hb⟩ := not_disjoint_iff.mp hd
        let : Finite w.map.Dart := ha.2
        obtain ⟨Ta,hTa⟩ := a.val.terminal_pointed ha.1
        obtain ⟨Tb,hTb⟩ := b.val.terminal_pointed hb.1
        have hpre (i : ℕ) := a.val.prefix_agrees ha.1.1 hb.1.1 Ta Tb hTa hTb (i := i)
        have ht := low_time_eq a.property b.property hpre
        have he := a.val.same_of_shared_code ha.1.1 hb.1.1 Ta Tb hTa hTb ht
        exact Or.inl ⟨congrArg (· ∩ G) he.2,congrArg (· ∩ F) he.1⟩
    · rw [hratio]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right a.property.1 hℓ'.le)) _
  have hH : μ (⋃ a : H, PU a.val) ≤ ENNReal.ofReal (ℓ/y) * U (⋃ a : H, UU a.val) := by
    refine measure_iUnion_le_mul_of_paired_cylinders (fun a : H => PU a.val) (fun a => UU a.val)
      (fun a => hUnull a.val) (fun a b => ?_) (fun a => ?_)
    · by_cases hd : Disjoint (UU a.val) (UU b.val)
      · exact Or.inr hd
      · obtain ⟨u,ha,hb⟩ := not_disjoint_iff.mp hd
        let Ta := infiniteFrontierMark A ha.2.approx ha.2.frontier a.val.1
        let Tb := infiniteFrontierMark A ha.2.approx ha.2.frontier b.val.1
        have hTa := a.val.terminal_infinite ha.2 ha.1
        have hTb := b.val.terminal_infinite ha.2 hb.1
        have hpre (i : ℕ) := a.val.prefix_agrees ha.1.1 hb.1.1 Ta Tb hTa hTb (i := i)
        have ht := high_time_eq a.property b.property hpre
        have he := a.val.same_of_shared_code ha.1.1 hb.1.1 Ta Tb hTa hTb ht
        exact Or.inl ⟨congrArg (· ∩ F) he.1,congrArg (· ∩ G) he.2⟩
    · obtain ⟨i,hi,hil,hif,hh,hbf⟩ := a.property
      rw [hratio,← mul_assoc,← ENNReal.ofReal_mul (div_nonneg hℓ'.le hy.le)]
      refine le_mul_of_one_le_left' ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have he : (ℓ : ℝ) / y * ((a.val.halfPerim a.val.1 : ℝ) / ℓ) =
          (a.val.halfPerim a.val.1 : ℝ) / y := by field_simp
      rw [he]
      exact (le_div_iff₀ hy).mpr (by simpa only [one_mul] using hh)
  have hsub : (⋃ a : H, UU a.val) ⊆ ⋃ a : L, UU a.val := by
    intro u hu
    obtain ⟨a,ha⟩ := mem_iUnion.mp hu
    obtain ⟨i,hi,hil,hif,_,_⟩ := a.property
    let T := infiniteFrontierMark A ha.2.approx ha.2.frontier a.val.1
    have hT := a.val.terminal_infinite ha.2 ha.1
    obtain ⟨b,hb,hbS,hbT,hbst⟩ := MarkedGlobalHistory.exists_code ha.2.approx ha.2.perimeter T hi
    have hP' : EntersLow z b := by
      unfold EntersLow
      rw [hb]
      exact ⟨by rwa [hbst i le_rfl,← a.val.trace_agrees ha.1.1 T hT i hi],
        fun j hj => by
          rw [hbst j hj.le,← a.val.trace_agrees ha.1.1 T hT j (hj.le.trans hi)]
          exact hif j hj⟩
    refine mem_iUnion.mpr ⟨⟨b,hP'⟩,⟨hbS,fun d hd => ?_⟩,ha.2⟩
    exact (Option.some.inj (hbT.symm.trans hd)) ▸ T.marked i hi
  have hfinal : μ (⋃ a : H, a.val.pointed) = μ (⋃ a : H, PU a.val) := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with w hw
    exact propext ⟨fun h => by
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨a,ha,hw⟩,
      fun h => by
        obtain ⟨a,ha,_⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨a,ha⟩⟩
  let : IsProbabilityMeasure μ := N12.pointedBoltzmannLaw_prob q hℓ (partWpt_pos hq hℓ)
    (partWpt_ne_top hq hℓ).lt_top
  rw [hfinal]
  calc
    _ ≤ ENNReal.ofReal (ℓ/y) * U (⋃ a : L, UU a.val) := hH.trans (mul_le_mul_right (measure_mono hsub) _)
    _ ≤ ENNReal.ofReal (ℓ/y) * ENNReal.ofReal (z/ℓ) := by
      apply mul_le_mul_right
      have H : μ (⋃ a : L, PU a.val) ≤ 1 := prob_le_one
      exact hL.trans ((mul_le_mul_right H (ENNReal.ofReal (z/ℓ))).trans_eq (mul_one _))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg hℓ'.le hy.le)]
      congr 1
      field_simp [hℓ'.ne']

private theorem watched_pointed_index_of_trace {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {w : PMap} [Finite w.map.Dart] {k n r : ℕ} {d : w.map.Dart} {b : List w.map.Dart}
    (T : FrontierMark A w.map (fun d => w.pt ∈ fillingVertices d) n) (hb : T.hole n = b)
    (hs : A.distSeq w.map (EdgePeelingAlgorithm.pickPointed w.map.toRootedMap w.pt) k = (r,some b))
    (hr : r ≤ n) (hn : A.next w.map (A.explore w.map n) = some d) (hd : d ∈ b)
    (hfirst : ∀ t, r ≤ t → t < n → ∀ v ∈ b, A.next w.map (A.explore w.map t) ≠ some v) :
    T.peels n = k := by
  let pick := EdgePeelingAlgorithm.pickPointed w.map.toRootedMap w.pt
  obtain ⟨r',hr',hs',hf'⟩ := T.distSeq_at (s := n) le_rfl
  change A.distSeq w.map pick (T.peels n) = (r',some (T.hole n)) at hs'
  rw [hb] at hs' hf'
  have H := distSeq_time_monotone A hA w.map pick (fun h => List.mem_of_find?_eq_some h)
  have he := distSeq_succ_of_first A w.map pick hs hr hn hd hfirst
  have he' := distSeq_succ_of_first A w.map pick hs' hr' hn hd hf'
  rcases lt_trichotomy (T.peels n) k with h | h | h
  · have H' := H (Nat.succ_le_of_lt h)
    change (A.distSeq w.map pick (T.peels n+1)).1 ≤ (A.distSeq w.map pick k).1 at H'
    rw [he',hs] at H'
    omega
  · exact h
  · have H' := H (Nat.succ_le_of_lt h)
    change (A.distSeq w.map pick (k+1)).1 ≤ (A.distSeq w.map pick (T.peels n)).1 at H'
    rw [he,hs'] at H'
    omega

private theorem traced_return_exists_cylinder
    {A : EdgePeelingAlgorithm} {ℓ : ℕ} {w : PMap} [Finite w.map.Dart]
    (hp : w.map.perimeter = 2*ℓ) {n : ℕ}
    (T : FrontierMark A w.map (fun d => w.pt ∈ fillingVertices d) n)
    {z y : ℝ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n)
    (hlow : ((T.hole i).length / 2 : ℕ) ≤ z)
    (hhigh : y ≤ ((T.hole j).length / 2 : ℕ)) :
    ∃ a : MarkedGlobalHistory A ℓ, w ∈ a.pointed ∧ ReturnsHigh z y a := by
  let P s : ℝ := ((T.hole s).length / 2 : ℕ)
  let hI : ∃ s, P s ≤ z := ⟨i,hlow⟩
  let i₀ := Nat.find hI
  have hi₀ : i₀ ≤ i := Nat.find_min' hI hlow
  have hi₀lo : P i₀ ≤ z := Nat.find_spec hI
  have hi₀first (s : ℕ) (hs : s < i₀) : z < P s := lt_of_not_ge (Nat.find_min hI hs)
  let hJ : ∃ t, i₀ ≤ t ∧ y ≤ P t := ⟨j,hi₀.trans hij,hhigh⟩
  let j₀ := Nat.find hJ
  obtain ⟨hlo,hhi⟩ := Nat.find_spec hJ
  have hj₀ : j₀ ≤ j := Nat.find_min' hJ ⟨hi₀.trans hij,hhigh⟩
  obtain ⟨a,ha,haS,haT,haP⟩ := MarkedGlobalHistory.exists_code (finite_hasFiniteApproximants w.map)
    hp T (hj₀.trans hj)
  refine ⟨a,⟨haS,fun b hb => ?_⟩,?_⟩
  · exact (Option.some.inj (haT.symm.trans hb)) ▸ T.marked _ (hj₀.trans hj)
  · refine ⟨i₀,ha.symm ▸ hlo,?_,fun s hs => ?_,?_,fun s hs hs' => ?_⟩
    · rwa [haP i₀ hlo]
    · rw [haP s (hs.le.trans hlo)]
      exact hi₀first s hs
    · rwa [ha,haP _ le_rfl]
    · rw [ha] at hs'
      rw [haP _ hs'.le]
      exact lt_of_not_ge (fun H => Nat.find_min hJ hs' ⟨hs,H⟩)

/-- The all-time small-to-high excursion bound for the actual pointed
watch, by stopped marked-cylinder density. -/
theorem measure_pointed_lowThenHigh_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {z y : ℝ} (hy : 0 < y) :
    pointedBoltzmannLaw q ℓ {w | ∃ i j, i ≤ j ∧ (A.perimPointed w i : ℝ) ≤ z ∧
      y ≤ (A.perimPointed w j : ℝ)} ≤ ENNReal.ofReal (z/y) := by
  obtain ⟨U,hU⟩ := existsInfiniteBoltzmann_proof q c γ θ hq ℓ hℓ
  refine (measure_mono_ae ?_).trans (measure_pointed_return_cylinders_le hq A hℓ hU hy)
  filter_upwards [ae_perimeter_pointedBoltzmann q ℓ,ae_pointedBoltzmann_finiteDart q ℓ] with w hw hf
    ⟨i,j,hij,hlo,hhi⟩
  let : Finite w.map.Dart := hf
  have hj : 0 < A.perimPointed w j := by exact_mod_cast hy.trans_le hhi
  obtain ⟨n,r,b,d,hb,hm,hs,hr,hn,hd,hfirst⟩ := exists_pointedWatch hA w hj
  let T := pointedFrontierMark A w hb hm
  have hTb : T.hole n = b := (T.unique n le_rfl b hb hm).symm
  have hjT := watched_pointed_index_of_trace hA T hTb hs hr hn hd hfirst
  obtain ⟨s,hst,hsT⟩ := T.peels_attains (hjT.symm ▸ hij : i ≤ T.peels n)
  have hP (k t : ℕ) (ht : t ≤ n) (he : T.peels t = k) :
      A.perimPointed w k = (T.hole t).length / 2 := by
    obtain ⟨s',_,hs',_⟩ := T.distSeq_at ht
    rw [he] at hs'
    unfold EdgePeelingAlgorithm.perimPointed EdgePeelingAlgorithm.distHalfPerim
    change A.distSeq w.map (EdgePeelingAlgorithm.pickPointed w.map.toRootedMap w.pt) k = _ at hs'
    rw [hs']
    rfl
  rw [hP i s hst hsT] at hlo
  rw [hP j n le_rfl hjT] at hhi
  obtain ⟨a,ha,hA'⟩ := traced_return_exists_cylinder hw T hst le_rfl hlo hhi
  exact mem_iUnion.mpr ⟨⟨a,hA'⟩,ha⟩

end GrowthFragmentationMartingales.T68
