/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import GrowthFragmentationMartingales.Proofs.T68R.DepthMartingale
public import GrowthFragmentationMartingales.Proofs.T68R.HeightCalibration
public import GrowthFragmentationMartingales.Proofs.T68.PeelingCylinder

public section

open Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A binary peel changes the cycle martingale by replacing the
mother's harmonic weight by the two actual daughters' weights. -/
theorem LargeSplitAt.cycleMart_change {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart]
    {cutoff n : ℕ} (h : LargeSplitAt A m cutoff n)
    (q : ℕ → NNReal) (γ : ℝ) (hw : ∀ s, 0 ≤ fUp q γ s) :
    ∃ (s a b : ℕ), cutoff < a ∧ cutoff < b ∧ s = a + b + 1 ∧
      fUp q γ s ≤ A.cycleMart q γ n m ∧
      A.cycleMart q γ n m - A.cycleMart q γ (n + 1) m =
        fUp q γ s - fUp q γ a - fUp q γ b := by
  obtain ⟨d, c, b₀, b₁, hd, hc, hdc, hchildren, h₀, h₁⟩ := h
  let e := A.explore m n
  let F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  obtain ⟨l, r, hholes⟩ := List.append_of_mem hc
  change e.holes = _ at hholes
  have hnext : (A.explore m (n + 1)).holes = l ++ [b₀, b₁] ++ r := by
    rw [EdgePeelingAlgorithm.explore, hd, holes_peel_at F hholes hdc, hchildren]
  let F' := frontier_of_reachable (perimeter_pos m) (explore_reachable A m (n + 1))
  have even (b : List m.Dart) (hb : b ∈ [b₀, b₁]) : Even b.length := by
    have H := cutRootedMap_even_perimeter F'
      (show b ∈ (A.explore m (n + 1)).holes from hnext.symm ▸
        List.mem_append_left _ (List.mem_append_right _ hb))
    rwa [cutRootedMap_perimeter] at H
  have hf : m.leftFace d ∈ e.faces := by
    by_contra hn
    change m.leftFace d ∉ (A.explore m n).faces at hn
    simp [peelHole, hn] at hchildren
  have hop : m.edge d ∈ after d c := by
    have H : m.edge d ∈ d :: after d c := by
      rw [cons_after hdc, List.mem_rotate]
      exact F.opposite_mem hc hdc hf
    exact (List.mem_cons.mp H).resolve_left (m.edge_ne d)
  have he : [gluingFront d c, gluingBack d c].filter (· ≠ []) = [b₀, b₁] :=
    (peelHole_eq_gluingDaughters hf).symm.trans hchildren
  have hl : ([gluingFront d c, gluingBack d c].filter (· ≠ [])).length =
      [gluingFront d c, gluingBack d c].length := by rw [he]; rfl
  rw [List.filter_eq_self.mpr ((List.length_filter_eq_length_iff.mp hl))] at he
  obtain ⟨hfront, hback⟩ : gluingFront d c = b₀ ∧ gluingBack d c = b₁ := by simpa using he
  have hlen := congrArg List.length (split_arc_at hop)
  change (after d c).length = (gluingFront d c ++ m.edge d :: gluingBack d c).length at hlen
  rw [hfront, hback, List.length_append, List.length_cons] at hlen
  have hbefore := congrArg List.length (cons_after hdc)
  rw [List.length_cons, List.length_rotate] at hbefore
  have hs : c.length / 2 = b₀.length / 2 + b₁.length / 2 + 1 := by
    obtain ⟨a, ha⟩ := even b₀ (by simp)
    obtain ⟨b, hb⟩ := even b₁ (by simp)
    omega
  refine ⟨c.length / 2, b₀.length / 2, b₁.length / 2, h₀, h₁, hs, ?_, ?_⟩
  · unfold EdgePeelingAlgorithm.cycleMart
    change _ ≤ (e.holes.map _).sum
    rw [hholes]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have hl := List.sum_nonneg (l := l.map fun cy => fUp q γ (cy.length / 2))
      (fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact hw _)
    have hr := List.sum_nonneg (l := r.map fun cy => fUp q γ (cy.length / 2))
      (fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact hw _)
    linarith
  · unfold EdgePeelingAlgorithm.cycleMart
    change (e.holes.map _).sum - _ = _
    rw [hholes, hnext]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    ring

private theorem exists_power_split_gap {p b K : ℝ} (hp : 1 < p)
    (hb : 0 < b) (hK : b ≤ K) :
    ∃ d > 0, ∀ x ∈ Icc b K, ∀ y ∈ Icc b K, d ≤ (x + y) ^ p - x ^ p - y ^ p := by
  let f (z : ℝ × ℝ) : ℝ := (z.1 + z.2) ^ p - z.1 ^ p - z.2 ^ p
  have hf : Continuous f := by
    refine (((continuous_fst.add continuous_snd).rpow_const (fun _ => Or.inr (by linarith))).sub
      (continuous_fst.rpow_const (fun _ => Or.inr (by linarith)))).sub
      (continuous_snd.rpow_const (fun _ => Or.inr (by linarith)))
  have hpos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < f (x, y) := by
    have H (z : ℝ) (hz : 0 < z) (hz' : z < x + y) :
        z ^ p < z * (x + y) ^ (p - 1) := by
      nth_rw 1 [show p = 1 + (p - 1) by ring, Real.rpow_add hz, Real.rpow_one]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hz.le hz' (by linarith)) hz
    have h₁ := H x hx (lt_add_of_pos_right _ hy)
    have h₂ := H y hy (lt_add_of_pos_left _ hx)
    dsimp [f]
    rw [show (x + y) ^ p = x * (x + y) ^ (p - 1) + y * (x + y) ^ (p - 1) by
      nth_rw 1 [show p = 1 + (p - 1) by ring, Real.rpow_add (add_pos hx hy), Real.rpow_one, add_mul]]
    linarith
  obtain ⟨z, hz, hzmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := Icc b K ×ˢ Icc b K) ⟨(b, b), ⟨le_rfl, hK⟩, ⟨le_rfl, hK⟩⟩ hf.continuousOn
  exact ⟨f z, hpos _ _ (hb.trans_le hz.1.1) (hb.trans_le hz.2.1),
    fun x hx y hy => hzmin (show (x, y) ∈ Icc b K ×ˢ Icc b K from ⟨hx, hy⟩)⟩

/-- Two macroscopic daughters enforce a downward jump in the
normalized cycle martingale, uniformly while that martingale is bounded. -/
theorem eventually_largeSplit_cycleMart_drop {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (k : ℕ)
    {M : ℝ} (_hM : 0 < M) :
    ∃ δ > 0, ∀ᶠ ℓ in atTop, ∀ (m : BMap) [Finite m.Dart] (n : ℕ),
      LargeSplitAt layerAlgorithm m (ℓ / (k + 1)) n →
      layerAlgorithm.cycleMart q γ n m / (ℓ : ℝ) ^ (θ + 3 / 2) ≤ M →
      δ ≤ (layerAlgorithm.cycleMart q γ n m - layerAlgorithm.cycleMart q γ (n + 1) m) /
        (ℓ : ℝ) ^ (θ + 3 / 2) := by
  let p := θ + 3 / 2
  have hp : 1 < p := by dsimp [p]; linarith
  let b₀ : ℝ := 1 / (k + 1 : ℝ)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  obtain ⟨a₀, ha₀, hlow⟩ := exists_fUp_lower_power_bound hq
  let K := max b₀ ((M / a₀) ^ p⁻¹)
  have hK : 0 < K := hb₀.trans_le (le_max_left _ _)
  obtain ⟨g, hg, hgap⟩ := exists_power_split_gap hp hb₀ (show b₀ ≤ K from le_max_left _ _)
  obtain ⟨B, hB, herror⟩ := exists_fUp_power_error hq
  let η := B * g / (6 * K ^ p)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L, _, _, hlarge, _⟩ := herror η hη
  refine ⟨B * g / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (L * (k + 1)) : ℕ)] with ℓ hℓ m hm n hsplit hbound
  have hℓpos : 0 < ℓ := (le_max_left _ _).trans hℓ
  have hℓR : 0 < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hℓpow : 0 < (ℓ : ℝ) ^ p := Real.rpow_pos_of_pos hℓR _
  have hn (a : ℕ) (ha : ℓ / (k + 1) < a) : b₀ ≤ (a : ℝ) / ℓ := by
    have hna := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp ha
    have hra : (ℓ : ℝ) ≤ a * (k + 1 : ℝ) := by exact_mod_cast hna.le
    apply (le_div_iff₀ hℓR).mpr
    change 1 / ((k : ℝ) + 1) * ℓ ≤ _
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr hra
  have hnL (a : ℕ) (ha : ℓ / (k + 1) < a) : L ≤ a := by
    have he := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp ha
    exact Nat.le_of_mul_le_mul_right ((le_max_right _ _).trans (hℓ.trans he.le)) (Nat.succ_pos k)
  have hw (a : ℕ) : 0 ≤ fUp q γ a := by
    have hγ := hq.2.2.1
    unfold fUp hUp hDown
    positivity
  obtain ⟨s, a, b, ha, hb, hs, hweight, hdelta⟩ := hsplit.cycleMart_change q γ hw
  have hS : 0 < s := by omega
  have hTop : (s : ℝ) / ℓ ≤ K := by
    have H := (div_le_div_of_nonneg_right ((hlow s hS).trans hweight) hℓpow.le).trans hbound
    rw [mul_div_assoc, ← Real.div_rpow (Nat.cast_nonneg s) hℓR.le] at H
    have H' := (le_div_iff₀ ha₀).mpr (by simpa only [mul_comm] using H)
    have HK : (s : ℝ) / ℓ ≤ (M / a₀) ^ p⁻¹ := by
      have hh := Real.rpow_le_rpow (z := p⁻¹) (by positivity : 0 ≤ ((s : ℝ) / ℓ) ^ p) H' (by positivity)
      rwa [Real.rpow_rpow_inv (by positivity) (zero_lt_one.trans hp).ne'] at hh
    exact HK.trans (le_max_right _ _)
  have haS : a ≤ s := by omega
  have hbS : b ≤ s := by omega
  have haK : (a : ℝ) / ℓ ≤ K :=
    (div_le_div_of_nonneg_right (by exact_mod_cast haS) hℓR.le).trans hTop
  have hbK : (b : ℝ) / ℓ ≤ K :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hbS) hℓR.le).trans hTop
  have hab : (a : ℝ) / ℓ + (b : ℝ) / ℓ ≤ (s : ℝ) / ℓ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show a + b ≤ s by omega)) hℓR.le
  have hg' := (hgap ((a : ℝ) / ℓ) ⟨hn _ ha, haK⟩ ((b : ℝ) / ℓ) ⟨hn _ hb, hbK⟩).trans
    (sub_le_sub_right (sub_le_sub_right
      (Real.rpow_le_rpow (by positivity) hab (zero_lt_one.trans hp).le) _) _)
  have terr (u : ℕ) (hL : L ≤ u) (hK : (u : ℝ) / ℓ ≤ K) :
      |fUp q γ u / (ℓ : ℝ) ^ p - B * ((u : ℝ) / ℓ) ^ p| ≤ η * K ^ p := by
    have H := div_le_div_of_nonneg_right (hlarge u hL) hℓpow.le
    rw [mul_div_assoc, ← Real.div_rpow (Nat.cast_nonneg u) hℓR.le] at H
    have He : |fUp q γ u / (ℓ : ℝ) ^ p - B * ((u : ℝ) / ℓ) ^ p| =
        |fUp q γ u - B * (u : ℝ) ^ p| / (ℓ : ℝ) ^ p := by
      rw [Real.div_rpow (Nat.cast_nonneg u) hℓR.le, ← mul_div_assoc, ← sub_div, abs_div,
        abs_of_pos hℓpow]
    rw [He]
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hK (zero_lt_one.trans hp).le) hη.le)
  have ea := (abs_le.mp (terr a (hnL a ha) haK)).2
  have eb := (abs_le.mp (terr b (hnL b hb) hbK)).2
  have es := (abs_le.mp (terr s ((hnL a ha).trans haS) hTop)).1
  have heta : 3 * (η * K ^ p) = B * g / 2 := by
    dsimp [η]
    have hpow : K ^ p ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
    field_simp
    ring
  change _ ≤ _ / (ℓ : ℝ) ^ p
  rw [hdelta, sub_div, sub_div]
  linarith [mul_le_mul_of_nonneg_left hg' hB.le]

/-- The probability of arbitrarily many retained binary splits is
small uniformly at large starting perimeters under the ordinary law. -/
theorem tendsto_ordinary_largeSplit_tail {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (k : ℕ) :
    Tendsto (fun D : ℕ => limsup (fun n => boltzmannLaw q (n + 1)
      {m | ∃ N, D < ((Finset.range N).filter
        (LargeSplitAt layerAlgorithm m ((n + 1) / (k + 1)))).card}) atTop) atTop (𝓝 0) := by
  let p := θ + 3 / 2
  obtain ⟨B, hB, hnorm⟩ := exists_tendsto_fUp_div_power hq
  rw [tendsto_order]
  refine ⟨fun _ h => (h.not_ge bot_le).elim, ?_⟩
  intro ε hε
  obtain ⟨ε', hε', hεlt⟩ := exists_between hε
  have hεtop : ε' ≠ ⊤ := (hεlt.trans_le le_top).ne
  let e := ε'.toReal
  have he : 0 < e := ENNReal.toReal_pos hε'.ne' hεtop
  let M := (B + 1) / (e / 2)
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall : (B + 1) / M = e / 2 := by dsimp [M]; field_simp
  obtain ⟨δ, hδ, hsplit⟩ := eventually_largeSplit_cycleMart_drop hq hθ k hM
  let a := δ ^ 2 / (1 + M) ^ 3
  have ha : 0 < a := by dsimp [a]; positivity
  have hreal : Tendsto (fun D : ℕ => 1 / (a * ((D : ℝ) + 1))) atTop (𝓝 0) := by
    have H := (tendsto_const_div_atTop_nhds_zero_nat (1 / a)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, div_div, mul_comm] using H
  filter_upwards [hreal.eventually_lt_const (half_pos he)] with D hD
  have hrat : ENNReal.ofReal ((B + 1) / M) +
      ENNReal.ofReal (1 / (a * ((D : ℝ) + 1))) < ε := by
    rw [hsmall, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le
      (show ENNReal.ofReal e ≤ ε from (ENNReal.ofReal_toReal hεtop).trans_le hεlt.le)
  refine lt_of_le_of_lt (limsup_le_of_le isCobounded_le_of_bot ?_) hrat
  have hsuc := tendsto_add_atTop_nat 1
  filter_upwards [hsuc.eventually hsplit,
    hsuc.eventually (hnorm.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one))] with n hn hinit
  let ℓ := n + 1
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  let X (j : ℕ) (m : BMap) := layerAlgorithm.cycleMart q γ j m / (ℓ : ℝ) ^ p
  have hX : Martingale X layerAlgorithm.filtration μ := by
    have H := (P64.martingale_cycleMart hq (Nat.succ_pos n) layerAlgorithm).smul (((ℓ : ℝ) ^ p)⁻¹)
    have heq : (((ℓ : ℝ) ^ p)⁻¹) • layerAlgorithm.cycleMart q γ = X := by
      funext j m
      change ((ℓ : ℝ) ^ p)⁻¹ * layerAlgorithm.cycleMart q γ j m =
        layerAlgorithm.cycleMart q γ j m / (ℓ : ℝ) ^ p
      rw [div_eq_mul_inv, mul_comm]
    rw [heq] at H
    exact H
  have hnon (j : ℕ) (m : BMap) : 0 ≤ X j m :=
    div_nonneg (P64.cycleMart_nonneg layerAlgorithm hq j m) (by positivity)
  let E := {m : BMap | ∃ j, M ≤ X j m}
  let G := {m : BMap | ∃ N, D < ((Finset.range N).filter
    (fun j => X j m ≤ M ∧ δ ≤ X j m - X (j + 1) m)).card}
  have hE : μ E ≤ ENNReal.ofReal ((B + 1) / M) := by
    let T := M.toNNReal
    have hT : (T : ℝ) = M := Real.coe_toNNReal _ hM.le
    have H := Proposition15Node.maximal_on_history hX hnon 0 MeasurableSet.univ T
    simp only [zero_add, inter_univ, Measure.restrict_univ, hT] at H
    change (T : ℝ≥0∞) * μ E ≤ _ at H
    have hi : ∫⁻ m, ENNReal.ofReal (X 0 m) ∂μ ≤ ENNReal.ofReal (B + 1) := by
      calc
        _ ≤ ∫⁻ _ : BMap, ENNReal.ofReal (B + 1) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m hm
          apply ENNReal.ofReal_le_ofReal
          dsimp only [X]
          rw [P64.cycleMart_zero_of_perimeter _ _ _ hm.2]
          exact hinit.le
        _ = _ := by simp
    rw [show (T : ℝ≥0∞) = ENNReal.ofReal M from rfl, mul_comm] at H
    rw [ENNReal.ofReal_div_of_pos hM]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hM).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (H.trans hi)
  have hG : μ G ≤ ENNReal.ofReal (1 / (a * ((D : ℝ) + 1))) := by
    have hpos : 0 < a * ((D : ℝ) + 1) := by positivity
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact measure_count_large_martingale_drops_le hX (fun j => ae_of_all _ (hnon j)) hδ hM.le D
  refine (measure_mono_ae ?_).trans ((measure_union_le E G).trans (add_le_add hE hG))
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm hm'
  let : Finite m.Dart := hm
  by_cases hE' : m ∈ E
  · exact Or.inl hE'
  · refine Or.inr ?_
    obtain ⟨N, hN⟩ := hm'
    refine ⟨N, hN.trans_le (Finset.card_le_card ?_)⟩
    intro j hj
    obtain ⟨hjN, hsp⟩ := Finset.mem_filter.mp hj
    have hjM : X j m ≤ M := le_of_lt (lt_of_not_ge fun H => hE' ⟨j, H⟩)
    have hdrop := hn m j hsp hjM
    rw [sub_div] at hdrop
    exact Finset.mem_filter.mpr ⟨hjN, hjM, hdrop⟩

/-- The full count bound applies to each addressed cutoff path on a
bounded height interval. -/
theorem deep_retainedLabelPathAt_subset_largeSplit_count (θ : ℝ) (cutoff ℓ D : ℕ) (T : ℝ≥0) :
    {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ cutoff ℓ m t u} ⊆
      {m | ∃ N, D < ((Finset.range N).filter
        (LargeSplitAt layerAlgorithm m cutoff)).card} := by
  rintro m ⟨u, hu, t, _, ht⟩
  unfold retainedLabelPathAt retainedLabelAt at ht
  split at ht
  · rename_i h
    let n := Nat.find h
    dsimp only at ht
    split at ht
    · rename_i hslot
      obtain ⟨i, hi⟩ := hslot
      have hentry : ((retainedAddresses layerAlgorithm m cutoff n)[i.val].1, some u) ∈
          retainedAddresses layerAlgorithm m cutoff n := by
        rw [← hi, Prod.mk.eta]
        exact List.getElem_mem i.isLt
      exact ⟨n, hu.trans_le (retainedAddresses_depth_le_split_count _ _ _ _ _ _ hentry)⟩
    · exact (lt_irrefl _ ht).elim
  · exact (lt_irrefl _ ht).elim

/-- The depth bound specialized to a reciprocal cutoff. -/
theorem deep_retainedLabelPath_subset_largeSplit_count (θ : ℝ) (k ℓ D : ℕ) (T : ℝ≥0) :
    {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k ℓ m t u} ⊆
      {m | ∃ N, D < ((Finset.range N).filter
        (LargeSplitAt layerAlgorithm m (ℓ / (k + 1)))).card} :=
  deep_retainedLabelPathAt_subset_largeSplit_count θ (ℓ / (k + 1)) ℓ D T

/-- The ordinary retained map depth is tight at every positive size
cutoff, uniformly over bounded height intervals. -/
theorem tendsto_ordinary_retainedDepth_tail {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => limsup (fun n => boltzmannLaw q (n + 1)
      {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k (n + 1) m t u})
      atTop) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_ordinary_largeSplit_tail hq hθ k)
    (fun _ => bot_le) fun D => limsup_le_limsup (Eventually.of_forall fun n =>
      measure_mono (deep_retainedLabelPath_subset_largeSplit_count θ k (n + 1) D T))

/-- For sufficiently large root perimeters, it suffices to dominate
one fixed positive reciprocal cutoff to get ordinary depth tightness. -/
theorem tendsto_ordinary_retainedDepthAt_tail {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (K : ℕ → ℕ) {k : ℕ}
    (hK : ∀ᶠ n in atTop, (n + 1) / (k + 1) ≤ K (n + 1)) (T : ℝ≥0) :
    Tendsto (fun D : ℕ => limsup (fun n => boltzmannLaw q (n + 1)
      {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ (K (n + 1)) (n + 1) m t u})
      atTop) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_ordinary_largeSplit_tail hq hθ k) (fun _ => bot_le) fun D => limsup_le_limsup ?_
  filter_upwards [hK] with n hn
  apply measure_mono
  intro m hm
  obtain ⟨N, hN⟩ := deep_retainedLabelPathAt_subset_largeSplit_count θ (K (n + 1)) (n + 1) D T hm
  refine ⟨N, hN.trans_le (Finset.card_le_card ?_)⟩
  intro j hj
  obtain ⟨hj, d, b, b₀, b₁, hd, hb, hdb, hpeel, h₀, h₁⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj, d, b, b₀, b₁, hd, hb, hdb, hpeel, hn.trans_lt h₀, hn.trans_lt h₁⟩

end GrowthFragmentationMartingales.T68R
