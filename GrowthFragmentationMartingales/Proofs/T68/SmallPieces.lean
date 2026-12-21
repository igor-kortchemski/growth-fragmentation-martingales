/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P64.Adapted
public import GrowthFragmentationMartingales.Proofs.T68.DiscreteTail
public import GrowthFragmentationMartingales.Proofs.T68.LayerAlgorithm
public import GrowthFragmentationMartingales.Proofs.T68.RankedCutoff
public import Mathlib.Probability.Martingale.OptionalStopping

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

theorem exists_fDown_power_bounds {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ (L U : ℝ), 0 < L ∧ 0 < U ∧
      ∀ (k : ℕ), 0 < k → L * (k : ℝ) ^ (θ+1/2) ≤ fDown q γ k ∧
        fDown q γ k ≤ U * (k : ℝ) ^ (θ+1/2) := by
  obtain ⟨L,U,N,hL,hU,hlo,hhi⟩ := largest_hittingWeight_power_bounds hq
  let r := θ+1/2
  have hr : 0 < r := by dsimp [r]; linarith [hq.2.2.2.1]
  have hw (k : ℕ) : perimeterHittingWeight .largest q γ k = 2 * (k : ℝ) * fDown q γ k := by
    rw [perimeterHittingWeight_largest, fUp, fDown, P61.hUp_eq_two_mul_hDown, mul_div_assoc]
  let L' := hDown (N+1) / (P66.tiltedPartition q γ 1 * ((N+1 : ℕ) : ℝ) ^ r)
  have hL' : 0 < L' := div_pos (N12.hDown_pos _) (mul_pos (P66.tiltedPartition_pos hq _)
    (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨min (L/2) L', U/2, lt_min (half_pos hL) hL', half_pos hU, fun k hk => ⟨?_,?_⟩⟩
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    by_cases hN : N ≤ k
    · have h := hlo k hN
      rw [hw, show θ+3/2 = r+1 by dsimp [r]; ring, Real.rpow_add hk', Real.rpow_one] at h
      have h' : (L/2) * (k : ℝ) ^ r ≤ fDown q γ k := by
        apply le_of_mul_le_mul_right _ hk'
        nlinarith
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hk'.le _)).trans h'
    · have hkn : k ≤ N+1 := by omega
      have hwk := P66.partWfull_mul_pow_antitoneOn hq (show 1 ∈ Ioi (0 : ℕ) by simp) hk (Nat.succ_le_of_lt hk)
      have hd := P66.hDown_antitone hkn
      have hpow : (k : ℝ)^r ≤ ((N+1 : ℕ) : ℝ)^r :=
        Real.rpow_le_rpow hk'.le (by exact_mod_cast hkn) hr.le
      have hW : L' * ((N+1 : ℕ) : ℝ)^r ≤ fDown q γ k := by
        calc
          _ = hDown (N+1) / P66.tiltedPartition q γ 1 := by
            dsimp [L']
            field_simp [P66.tiltedPartition_pos hq 1 |>.ne', Real.rpow_pos_of_pos
              (by positivity : 0 < ((N+1 : ℕ) : ℝ)) r |>.ne']
          _ ≤ hDown k / P66.tiltedPartition q γ k := by
            exact (div_le_div_of_nonneg_right hd (P66.tiltedPartition_pos hq 1).le).trans
              (div_le_div_of_nonneg_left (N12.hDown_pos k).le (P66.tiltedPartition_pos hq k) hwk)
          _ = _ := by unfold fDown P66.tiltedPartition; rfl
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hk'.le _)).trans
        ((mul_le_mul_of_nonneg_left hpow hL'.le).trans hW)
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h := hhi k
    rw [hw, show θ+3/2 = r+1 by dsimp [r]; ring, Real.rpow_add hk', Real.rpow_one] at h
    apply le_of_mul_le_mul_right _ hk'
    nlinarith

/-- Power mass of the holes whose half-perimeter divided by the initial
half-perimeter is at most the cutoff. -/
noncomputable def smallHolePower (A : EdgePeelingAlgorithm) (θ δ : ℝ) (ℓ : ℕ)
    (n : ℕ) (m : BMap) : ℝ :=
  ∑ i : Fin (A.explore m n).holes.length,
    let p : ℝ := ((A.explore m n).holes[i].length / 2 : ℕ)
    if p / ℓ ≤ δ then (p / ℓ) ^ (θ+3/2) else 0

/-- The area observable bounds the small-hole power simultaneously over
all exploration steps. The extra power is exactly one. -/
theorem smallHolePower_le_areaMart {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {L : ℝ} (hL : 0 < L)
    (hweight : ∀ (k : ℕ), 0 < k → L * (k : ℝ) ^ (θ+1/2) ≤ fDown q γ k)
    (A : EdgePeelingAlgorithm) {ℓ : ℕ} (hℓ : 0 < ℓ) {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (m : BMap) :
    smallHolePower A θ δ ℓ n m ≤ (δ / (L * (ℓ : ℝ) ^ (θ+1/2))) * A.areaMart q γ n m := by
  let r := θ+1/2
  have hr : 0 < r := by dsimp [r]; linarith [hq.2.2.2.1]
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  let C := δ / (L * (ℓ : ℝ)^r)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  unfold smallHolePower EdgePeelingAlgorithm.areaMart
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, mul_add, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (le_add_of_nonneg_left
    (mul_nonneg hC (Nat.cast_nonneg _)))
  let k := (A.explore m n).holes[i].length / 2
  have hw : 0 ≤ fDown q γ k := by
    unfold fDown
    positivity [N12.hDown_pos k, hq.2.2.1]
  change (if (k : ℝ) / ℓ ≤ δ then ((k : ℝ) / ℓ) ^ (θ+3/2) else 0) ≤ C * fDown q γ k
  split
  · rename_i h
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow (show θ+3/2 ≠ 0 by dsimp [r] at hr; linarith)]
      exact mul_nonneg hC (hk ▸ hw)
    have hkp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [show θ+3/2 = r+1 by dsimp [r]; ring, Real.rpow_add (div_pos hkp hl), Real.rpow_one]
    calc
      _ ≤ ((k : ℝ)/ℓ)^r * δ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity) _)
      _ = C * (L * (k : ℝ)^r) := by
        rw [Real.div_rpow hkp.le hl.le]
        dsimp [C]
        field_simp [hL.ne', (Real.rpow_pos_of_pos hl r).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hweight k (Nat.pos_of_ne_zero hk)) hC
  · exact mul_nonneg hC hw

private theorem areaMart_zero (A : EdgePeelingAlgorithm) (q : ℕ → NNReal) (γ : ℝ)
    (m : BMap) : A.areaMart q γ 0 m = fDown q γ (m.perimeter / 2) := by
  have he : internalVertexSet (WithHoles.start m.toRootedMap) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let d := Quotient.out x
    have H := hx d (Quotient.out_eq x)
    change m.leftFace d ∈ {m.externalFace} ∧ _ at H
    have hd : m.leftFace (m.edge (m.edge d)) = m.externalFace := by simpa only [m.edge_edge] using (Set.mem_singleton_iff.mp H.1)
    have hmem : m.edge d ∈ m.boundary := (boundary_mem (perimeter_pos m) _).mpr hd
    exact (H.2 m.boundary (List.mem_singleton_self _)).2 hmem
  have hInt : internalVertices (WithHoles.start m.toRootedMap) = 0 := by
    simp [internalVertices, he]
  unfold EdgePeelingAlgorithm.areaMart
  rw [EdgePeelingAlgorithm.explore, hInt]
  simp [WithHoles.start, length_boundary]

theorem measure_areaMart_sup_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    (ε : NNReal) :
    ε * boltzmannLaw q ℓ {u | ∃ n, (ε : ℝ) ≤ A.areaMart q γ n u} ≤
      ENNReal.ofReal (fDown q γ ℓ) := by
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  let X := A.areaMart q γ
  have hm := P64.martingale_areaMart hq hℓ A
  have hnon : 0 ≤ X := fun n u => P64.areaMart_nonneg A hq n u
  have hI (n : ℕ) : ∫ u, X n u ∂μ = fDown q γ ℓ := calc
    _ = ∫ u, μ[X n | A.filtration 0] u ∂μ :=
      (integral_condExp (A.filtration.le 0)).symm
    _ = ∫ u, X 0 u ∂μ := integral_congr_ae (P64.condExp_areaMart hq hℓ A (Nat.zero_le n))
    _ = _ := by
      have hzero : X 0 =ᵐ[μ] fun _ => fDown q γ ℓ := by
        filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m hm
        simp [X, areaMart_zero, hm.2]
      rw [integral_congr_ae hzero]
      simp
  let E (j : ℕ) := {u | ∃ n ≤ j, (ε : ℝ) ≤ X n u}
  have hE : Monotone E := fun _ _ h _ ⟨i,hi,hu⟩ => ⟨i,hi.trans h,hu⟩
  have he : {u | ∃ n, (ε : ℝ) ≤ X n u} = ⋃ j, E j := by
    ext u
    exact ⟨fun ⟨n,hn⟩ => mem_iUnion.mpr ⟨n,n,le_rfl,hn⟩,
      fun h => by obtain ⟨j,n,_,hn⟩ := mem_iUnion.mp h; exact ⟨n,hn⟩⟩
  change (ε : ℝ≥0∞) * μ {u | ∃ n, (ε : ℝ) ≤ X n u} ≤ _
  rw [he, hE.directed_le.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro j
  have hJ : E j = {u | (ε : ℝ) ≤ (Finset.range (j+1)).sup'
      Finset.nonempty_range_add_one (fun i => X i u)} := by
    ext u
    simp [E, Finset.le_sup'_iff]
  rw [hJ]
  refine (MeasureTheory.maximal_ineq hm.submartingale hnon (ε := ε) j).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact (setIntegral_le_integral (hm.integrable j) (ae_of_all _ (hnon j))).trans (hI j).le

/-- The uniform small-piece estimate for ordinary Boltzmann maps, taken
over all exploration states of any peeling algorithm. -/
theorem exists_measure_ordinary_smallHolePower_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EdgePeelingAlgorithm) {ℓ : ℕ}, 0 < ℓ →
      ∀ {δ ε : ℝ}, 0 < δ → 0 < ε →
        boltzmannLaw q ℓ {u | ∃ n, ε ≤ smallHolePower A θ δ ℓ n u} ≤
          ENNReal.ofReal (C * δ / ε) := by
  obtain ⟨L,U,hL,hU,H⟩ := exists_fDown_power_bounds hq
  let r := θ+1/2
  refine ⟨U/L, div_pos hU hL, ?_⟩
  intro A ℓ hℓ δ ε hδ hε
  let a := ε * (L * (ℓ : ℝ)^r) / δ
  have ha : 0 < a := by dsimp [a]; positivity
  let b := Real.toNNReal a
  have hb : (b : ℝ) = a := Real.coe_toNNReal _ ha.le
  let μ := boltzmannLaw q ℓ
  let E := {u | ∃ n, (b : ℝ) ≤ A.areaMart q γ n u}
  have hsub : {u | ∃ n, ε ≤ smallHolePower A θ δ ℓ n u} ⊆ E := by
    rintro u ⟨n,hn⟩
    refine ⟨n,?_⟩
    have hW := hn.trans (smallHolePower_le_areaMart hq hL (fun k hk => (H k hk).1)
      A hℓ hδ.le n u)
    rw [hb]
    apply (div_le_iff₀ hδ).mpr
    have hp : 0 < L * (ℓ : ℝ)^r := by positivity
    have H := (le_div_iff₀ hp (a := ε) (b := δ * A.areaMart q γ n u)).mp (by
      simpa only [div_mul_eq_mul_div, mul_comm δ] using hW)
    simpa only [a, mul_comm δ] using H
  refine (measure_mono hsub).trans ?_
  have hmass := measure_areaMart_sup_le hq hℓ A b
  change (b : ℝ≥0∞) * μ E ≤ _ at hmass
  have hEn : (b : ℝ≥0∞) ≠ 0 := by
    exact ne_of_gt (ENNReal.coe_pos.mpr (by exact_mod_cast hb.symm ▸ ha))
  have hmass' : μ E ≤ ENNReal.ofReal (fDown q γ ℓ) / (b : ℝ≥0∞) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hEn) (Or.inl ENNReal.coe_ne_top)).2
    rw [mul_comm]
    exact hmass
  have hratio : ENNReal.ofReal (fDown q γ ℓ) / (b : ℝ≥0∞) ≤
      ENNReal.ofReal (U / L * δ / ε) := by
    rw [← show ENNReal.ofReal (b : ℝ) = (b : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal, hb, ← ENNReal.ofReal_div_of_pos ha]
    apply ENNReal.ofReal_le_ofReal
    refine (div_le_div_of_nonneg_right (H ℓ hℓ).2 ha.le).trans_eq ?_
    have hp : 0 < (ℓ : ℝ)^r := by positivity
    change U * (ℓ : ℝ)^r / (ε * (L * (ℓ : ℝ)^r) / δ) = _
    field_simp [hL.ne',hp.ne', hδ.ne',hε.ne']
  exact hmass'.trans hratio

/-- The ordered exploration slots enumerate the frozen dual-ball cycles
without repetition, preserving their dart sets and cardinalities. -/
theorem exists_dualBallCycles_equiv_holes_exact (m : BMap) [Finite m.Dart] (r : ℕ) :
    ∃ (n : ℕ) (f : Fin (layerAlgorithm.explore m n).holes.length ≃
        dualBallCycles m.toRootedMap r),
      ∀ i, (f i).val = {d | d ∈ (layerAlgorithm.explore m n).holes[i]} ∧
        (f i).val.ncard = (layerAlgorithm.explore m n).holes[i].length := by
  obtain ⟨n,_,hcy⟩ := layerAlgorithm_attains_dualBall m r
  let e := layerAlgorithm.explore m n
  let f (i : Fin e.holes.length) : dualBallCycles m.toRootedMap r :=
    ⟨{d | d ∈ e.holes[i]}, by rw [hcy]; exact ⟨_,List.getElem_mem i.isLt,rfl⟩⟩
  have F : Frontier e := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  have H := List.nodup_flatten.mp F.nodup
  have hi : Function.Injective f := by
    intro i j h
    have H' := List.pairwise_iff_getElem.mp H.2
    have he := congrArg Subtype.val h
    change {d | d ∈ e.holes[i]} = {d | d ∈ e.holes[j]} at he
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil e.holes[i]
      (F.valid.nonempty _ (List.getElem_mem i.isLt))
    have hd' : d ∈ e.holes[j] := (Set.ext_iff.mp he d).mp hd
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (List.disjoint_left.mp (H' _ _ i.isLt j.isLt h) hd hd').elim
    · exact h
    · exact (List.disjoint_left.mp (H' _ _ j.isLt i.isLt h) hd' hd).elim
  have hs : Function.Surjective f := by
    intro s
    have H : s.val ∈ {s | ∃ c ∈ e.holes, s = {d | d ∈ c}} :=
      hcy ▸ s.property
    obtain ⟨c,hc,he⟩ := H
    obtain ⟨i,hi,hh⟩ := List.getElem_of_mem hc
    exact ⟨⟨i,hi⟩,Subtype.ext (by change {d | d ∈ e.holes[i]} = s.val; rw [hh,he])⟩
  refine ⟨n, Equiv.ofBijective f ⟨hi,hs⟩, fun i => ⟨rfl, ?_⟩⟩
  change {d | d ∈ e.holes[i]}.ncard = e.holes[i].length
  rw [show {d | d ∈ e.holes[i]} = (e.holes[i].toFinset : Set m.Dart) by ext; simp,
    Set.ncard_coe_finset]
  exact List.toFinset_card_of_nodup (H.1 e.holes[i] (List.getElem_mem i.isLt))

/-- The ordered exploration slots enumerate the frozen dual-ball cycles
without repetition, preserving the number of darts in each cycle. -/
theorem exists_dualBallCycles_equiv_holes (m : BMap) [Finite m.Dart] (r : ℕ) :
    ∃ (n : ℕ) (f : Fin (layerAlgorithm.explore m n).holes.length ≃
        dualBallCycles m.toRootedMap r),
      ∀ i, (f i).val.ncard = (layerAlgorithm.explore m n).holes[i].length := by
  obtain ⟨n,f,hf⟩ := exists_dualBallCycles_equiv_holes_exact m r
  exact ⟨n,f,fun i => (hf i).2⟩

/-- The probability of a large error from deleting small cycles in the
frozen ranked dual ball is uniformly small over all integer radii, under
the ordinary Boltzmann law. -/
theorem exists_measure_ordinary_rankedDualBall_cutoff_error_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ : ℕ}, 0 < ℓ → ∀ {δ ε : ℝ}, 0 < δ → 0 < ε →
      boltzmannLaw q ℓ {u | ∃ r : ℕ,
        let x (b : dualBallCycles u.toRootedMap r) := (b.val.ncard : ℝ) / 2 / ℓ
        ε ≤ (dist (rankFamily (θ+3/2) x)
          (rankFamily (θ+3/2) (fun b => if x b ≤ δ then 0 else x b))) ^ (θ+3/2)} ≤
        ENNReal.ofReal (C * δ / ε) := by
  obtain ⟨C,hC,H⟩ := exists_measure_ordinary_smallHolePower_le hq
  refine ⟨C,hC,?_⟩
  intro ℓ hℓ δ ε hδ hε
  refine (measure_mono_ae ?_).trans (H layerAlgorithm hℓ hδ hε)
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m hm
  let : Finite m.Dart := hm.1
  rintro ⟨r, hr⟩
  obtain ⟨n,f,hf⟩ := exists_dualBallCycles_equiv_holes m r
  let e := layerAlgorithm.explore m n
  let x (b : dualBallCycles m.toRootedMap r) := (b.val.ncard : ℝ) / 2 / ℓ
  let z (b : dualBallCycles m.toRootedMap r) : ℝ := if x b ≤ δ then 0 else x b
  let p := θ+3/2
  have hp : 1 ≤ p := by dsimp [p]; linarith [hq.2.2.2.1]
  let : Fintype (dualBallCycles m.toRootedMap r) := Fintype.ofEquiv _ f
  have hx (b : dualBallCycles m.toRootedMap r) : 0 ≤ x b := by dsimp [x]; positivity
  have hd := dist_rankFamily_rpow_le_of_le hp x z (fun b => by
    dsimp [z]
    split <;> positivity) (fun b => by dsimp [z]; split; exact hx b; exact le_rfl)
    ((hasSum_fintype (fun b => x b ^ p)).summable)
  have he : (∑' b, x b ^ p) - ∑' b, z b ^ p = smallHolePower layerAlgorithm θ δ ℓ n m := by
    simp only [tsum_fintype, ← Finset.sum_sub_distrib]
    rw [← f.sum_comp (fun b => x b ^ p - z b ^ p)]
    unfold smallHolePower
    apply Finset.sum_congr rfl
    intro i _
    let b := e.holes[i]
    have F : Frontier e := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
    have hb : b ∈ e.holes := List.getElem_mem i.isLt
    have hlen : Even b.length := (cutRootedMap_perimeter F hb) ▸ cutRootedMap_even_perimeter F hb
    let y : ℝ := ((b.length / 2 : ℕ) : ℝ) / ℓ
    have hx' : x (f i) = y := by
      have hh : (f i).val.ncard = b.length := hf i
      change ((f i).val.ncard : ℝ) / 2 / ℓ = ((b.length / 2 : ℕ) : ℝ) / ℓ
      rw [hh]
      congr 1
      obtain ⟨k,hk⟩ := hlen
      rw [hk, show (k+k)/2 = k by omega, Nat.cast_add]
      ring
    change x (f i) ^ p - z (f i) ^ p = if y ≤ δ then y^p else 0
    simp only [z, hx']
    by_cases h : y ≤ δ
    · simp [h, Real.zero_rpow (by linarith : p ≠ 0)]
    · simp [h]
  exact ⟨n, hr.trans (hd.trans_eq he)⟩

/-- A finite cutoff exploration stops after finitely many peels,
leaving only the frozen holes. -/
theorem cutoffLayerAlgorithm_stops (m : BMap) [Finite m.Dart] (cutoff : ℕ) :
    ∃ n, (cutoffLayerAlgorithm cutoff).next m ((cutoffLayerAlgorithm cutoff).explore m n) = none ∧
      ∀ c ∈ ((cutoffLayerAlgorithm cutoff).explore m n).holes, c.length / 2 ≤ cutoff := by
  let A := cutoffLayerAlgorithm cutoff
  suffices H : ∃ n, A.next m (A.explore m n) = none by
    obtain ⟨n,hn⟩ := H
    exact ⟨n,hn,(cutoffLayerAlgorithm_none_iff (explore_reachable A m n) cutoff).mp hn⟩
  by_contra! h
  have H (n : ℕ) : ∃ d, A.next m (A.explore m n) = some d :=
    Option.ne_none_iff_exists'.mp (h n)
  choose d hd using H
  have hgl (n : ℕ) : IsGlued (A.explore m (n+1)) (m.edge (d n)) := by
    rw [EdgePeelingAlgorithm.explore, hd n]
    exact (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)).peeled_glued
      (A.mem_hole m _ _ (hd n))
  have hne {i j : ℕ} (hij : i < j) : d i ≠ d j := by
    intro he
    have hg := explore_isGlued_mono (perimeter_pos m) A hij (m.edge (d i)) (hgl i)
    obtain ⟨c,hc,hm⟩ := A.mem_hole m _ _ (hd j)
    exact hg.2.2 (by simpa only [m.edge_edge, he] using List.mem_flatten.mpr ⟨c,hc,hm⟩)
  have hi : Function.Injective d := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne hij he).elim
    · exact hij
    · exact (hne hij he.symm).elim
  have : Finite ℕ := Finite.of_injective d hi
  exact not_finite ℕ

/-- The upper-root weight of frozen holes is bounded by twice the cutoff
times the current area observable. -/
theorem frozen_hole_weight_le_areaMart {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) (n cutoff : ℕ) (m : BMap) :
    (∑ i ∈ (Finset.univ : Finset (Fin (A.explore m n).holes.length)).filter
        (fun i => (A.explore m n).holes[i].length / 2 ≤ cutoff),
        fUp q γ ((A.explore m n).holes[i].length / 2)) ≤
      2 * (cutoff : ℝ) * A.areaMart q γ n m := by
  let p (i : Fin (A.explore m n).holes.length) := (A.explore m n).holes[i].length / 2
  have hw (i : Fin (A.explore m n).holes.length) : 0 ≤ fDown q γ (p i) := by
    unfold fDown
    positivity [N12.hDown_pos (p i), hq.2.2.1]
  change (∑ i ∈ Finset.univ.filter (fun i => p i ≤ cutoff), fUp q γ (p i)) ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => p i ≤ cutoff), 2 * (cutoff : ℝ) * fDown q γ (p i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [fUp, fDown, P61.hUp_eq_two_mul_hDown, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by gcongr) (hw i)
    _ ≤ ∑ i, 2 * (cutoff : ℝ) * fDown q γ (p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (by positivity) (hw i))
    _ ≤ _ := by
      unfold EdgePeelingAlgorithm.areaMart
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, mul_add, Finset.mul_sum]
      exact le_add_of_nonneg_left (by positivity)

end GrowthFragmentationMartingales.T68
