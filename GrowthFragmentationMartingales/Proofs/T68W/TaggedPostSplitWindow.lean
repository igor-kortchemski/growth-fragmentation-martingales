/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedMeshReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedRestartHeight

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66 P63

/-- After an aligned split, a shrinking window of own peels has
uniformly small perimeter error and contains no further large drop.
The right-hand window starts at the aligned split itself. -/
theorem eventually_tagged_mesh_postSplit_window {a : ℕ → ℝ≥0}
    (ha : ∀ i, 0 < a i) {u : ℕ → ℕ → ℝ} {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun i s => align i s) id atTop)
    {t : ℝ≥0}
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun i s => meshPath (a i) (u i) (align i s)) g atTop (Iic T))
    (M : ℕ → ℕ) (hM : Tendsto (fun i => ((M i : ℝ≥0)+1) / a i) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let k i := ⌈a i * align i t⌉₊
    ∀ᶠ i in atTop, (∀ j ≤ M i, |u i (k i+j) - g t| < ε) ∧
      ∀ j < M i, |u i (k i+j) - u i (k i+j+1)| < ε := by
  intro k
  let e := ε / 5
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨T,htT,hT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hg.isRightContinuous t).tendsto (Metric.ball_mem_nhds _ he))
  obtain ⟨R,htR,hRT⟩ := exists_between (show t < T from htT)
  let δ : ℝ≥0 := (R - t) / 3
  have hδ : 0 < δ := div_pos (tsub_pos_of_lt htR) (by norm_num)
  have hδ' : t + δ + δ ≤ R - δ := by
    have H : (δ : ℝ) = ((R : ℝ) - t) / 3 := by
      simp only [δ,NNReal.coe_div,NNReal.coe_sub htR.le,NNReal.coe_ofNat]
    have hle : δ ≤ R := by
      apply NNReal.coe_le_coe.mp
      rw [H]
      linarith [(show (0 : ℝ) ≤ t from t.2),(show (0 : ℝ) ≤ R from R.2)]
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add,NNReal.coe_sub hle,H]
    linarith
  have hwin : ∀ᶠ i in atTop, ∀ j ≤ M i, |u i (k i+j) - g t| < e+e := by
    filter_upwards [Metric.tendstoUniformly_iff.mp halign (δ : ℝ) (NNReal.coe_pos.mpr hδ),
      hM.eventually (Iio_mem_nhds hδ), Metric.tendstoUniformlyOn_iff.mp (hu R) e he] with i hi hMi hUi j hj
    let x := ((k i+j : ℕ) : ℝ≥0) / a i
    have hx₀ : align i t ≤ x := by
      apply (le_div_iff₀ (ha i)).mpr
      have H : (a i * align i t : ℝ≥0) ≤ (k i : ℝ≥0) := by
        exact_mod_cast Nat.le_ceil (a i * align i t)
      exact (mul_comm (align i t) (a i) ▸ H).trans (by exact_mod_cast Nat.le_add_right (k i) j)
    have hx₁ : x ≤ align i t + (((M i : ℝ≥0)+1) / a i) := by
      apply (div_le_iff₀ (ha i)).mpr
      rw [add_mul,div_mul_cancel₀ _ (ha i).ne',mul_comm (align i t) (a i)]
      have H : (k i : ℝ≥0) ≤ a i * align i t + 1 := by
        exact (Nat.ceil_lt_add_one (zero_le : 0 ≤ a i * align i t)).le
      push_cast
      calc
        (k i : ℝ≥0) + j ≤ (a i * align i t + 1) + M i := add_le_add H (Nat.cast_le.mpr hj)
        _ = _ := by ac_rfl
    have ht' := hi t
    have hR' := hi R
    rw [id_eq,NNReal.dist_eq] at ht' hR'
    have htx : align i t < t+δ := by
      have H := (abs_lt.mp ht').1
      exact_mod_cast (show ((align i t : ℝ≥0) : ℝ) < t + δ by linarith)
    have hRx : R-δ ≤ align i R := by
      have H := (abs_lt.mp hR').2
      by_cases h : δ ≤ R
      · apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_sub h]
        linarith
      · rw [tsub_eq_zero_of_le (le_of_not_ge h)]
        exact zero_le
    have hxR : x ≤ align i R := hx₁.trans
      ((add_lt_add htx (mem_Iio.mp hMi)).le.trans (hδ'.trans hRx))
    let s := (align i).symm x
    have hs₀ : t ≤ s := (align i).le_iff_le.mp (by simpa [s] using hx₀)
    have hs₁ : s ≤ R := (align i).le_iff_le.mp (by simpa [s] using hxR)
    have hgs : dist (g s) (g t) < e := by
      rcases eq_or_lt_of_le hs₀ with he' | hlt
      · simpa only [← he',dist_self] using he
      · exact hT ⟨hlt,hs₁.trans_lt hRT⟩
    have hf := hUi s hs₁
    have hx : meshPath (a i) (u i) x = u i (k i+j) := by
      unfold meshPath
      rw [show a i * x = (k i+j : ℕ) from by
          dsimp [x]
          rw [mul_comm,div_mul_cancel₀ _ (ha i).ne'],Nat.floor_natCast]
    rw [show align i s = x by simp [s],hx,dist_comm] at hf
    rw [← Real.dist_eq]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hf hgs)
  filter_upwards [hwin] with i hi
  refine ⟨fun j hj => ?_,fun j hj => ?_⟩
  · exact (hi j hj).trans (by dsimp [e]; linarith)
  · have H := abs_sub_le (u i (k i+j)) (g t) (u i (k i+j+1))
    have hj₁ := hi j hj.le
    have hj₂ := hi (j+1) hj
    rw [abs_sub_comm (g t)] at H
    rw [← Nat.add_assoc] at hj₂
    dsimp [e] at hj₁ hj₂
    linarith

/-- A partial turn with a linear own-peel budget is a shrinking window
on the `p^θ` peeling-time mesh. -/
theorem tendsto_tagged_partial_budget {θ : ℝ} (hθ : 1 < θ)
    {p M : ℕ → ℕ} (hp : ∀ i, 0 < p i) (hpInf : Tendsto p atTop atTop)
    {C : ℝ} (hM : ∀ᶠ i in atTop, (M i : ℝ) ≤ C * p i) :
    Tendsto (fun i => ((M i : ℝ≥0)+1) / ((p i : ℝ)^θ).toNNReal) atTop (𝓝 0) := by
  apply NNReal.tendsto_coe.mp
  have H := (tendsto_const_nhds (x := C+1)).mul
    ((tendsto_partialDaughter_heightOffset hθ).comp hpInf)
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => NNReal.coe_nonneg _) ?_
  filter_upwards [hM] with i hi
  have hp0 : 0 < (p i : ℝ) := Nat.cast_pos.mpr (hp i)
  have hp1 : (1 : ℝ) ≤ p i := by exact_mod_cast hp i
  have hpow : (p i : ℝ)^θ = (p i : ℝ) * (p i : ℝ)^(θ-1) := by
    conv_lhs => rw [show θ = 1 + (θ-1) by ring,Real.rpow_add hp0,Real.rpow_one]
  rw [NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,
    Real.coe_toNNReal _ (Real.rpow_nonneg hp0.le _),Function.comp_apply,hpow]
  have hpos : 0 < (p i : ℝ)^(θ-1) := Real.rpow_pos_of_pos hp0 _
  calc
    _ ≤ ((C+1) * (p i : ℝ)) / ((p i : ℝ) * (p i : ℝ)^(θ-1)) :=
      div_le_div_of_nonneg_right (by nlinarith [hp1,hi]) (mul_pos hp0 hpos).le
    _ = _ := by field_simp


/-- On a coupled tagged watch, the actual stopped daughter's perimeter
converges to the post-split mass. All own steps in the skipped prefix
remain close to that mass. The trace must stay live for the partial turn. -/
theorem eventually_taggedDaughterStop_of_aligned_mesh
    {θ : ℝ} (hθ : 1 < θ) {m : ℕ → BMap} (hm : ∀ i, HasFiniteApproximants (m i))
    {mark : ∀ i, List (m i).Dart → Prop} {j N slot p : ℕ → ℕ}
    (T : ∀ i, FrontierMark layerAlgorithm (m i) (mark i) (N i))
    (hN : ∀ i, j i+1 ≤ N i) {d : ∀ i, (m i).Dart}
    (hd : ∀ i, d i ∈ (T i).hole (j i))
    (hn : ∀ i, layerAlgorithm.next (m i) (layerAlgorithm.explore (m i) (j i)) = some (d i))
    (hslot : ∀ i, (layerAlgorithm.explore (m i) (j i+1)).holes[slot i]? = some ((T i).hole (j i+1)))
    (hp : ∀ i, 0 < p i) (hpInf : Tendsto p atTop atTop)
    {u : ℕ → ℕ → ℝ}
    (hread : ∀ i l, l ≤ N i → u i ((T i).peels l) = (((T i).hole l).length : ℝ) / 2 / p i)
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun i s => align i s) id atTop)
    {t : ℝ≥0} (ht : 0 < t) (hdrop : 0 < drop g t)
    (hu : ∀ V, TendstoUniformlyOn (fun i s =>
      meshPath ((p i : ℝ)^θ).toNNReal (u i) (align i s)) g atTop (Iic V))
    (hmatch : ∀ᶠ i in atTop, (T i).peels (j i)+1 = ⌈((p i : ℝ)^θ).toNNReal * align i t⌉₊)
    (hbudget : ∀ᶠ i in atTop,
      (T i).peels (j i)+1+((T i).hole (j i+1)).length ≤ (T i).peels (N i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ n ≤ N i, ∃ z, MarkedDaughterStop (mark i) (j i+1) (slot i)
      (boundarySideHeight (m i) (d i)) n z ∧
        ∀ l, j i+1 ≤ l → l ≤ n →
          |(((T i).hole l).length : ℝ) / 2 / p i - g t| < ε := by
  let a i := ((p i : ℝ)^θ).toNNReal
  let M i := ((T i).hole (j i+1)).length
  let k i := ⌈a i * align i t⌉₊
  have ha (i : ℕ) : 0 < a i := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hp i)) _)
  have he (i : ℕ) : (T i).peels (j i+1) = (T i).peels (j i)+1 := by
    rw [FrontierMark.peels,ite_eq_left ⟨d i,hd i,hn i⟩]
  obtain ⟨_,hpair⟩ := tendsto_tagged_mesh_jump_pair (Eventually.of_forall ha) hg ht hdrop (hu t)
  have hpost : Tendsto (fun i => u i (k i)) atTop (𝓝 (g t)) :=
    (continuous_fst.tendsto (g t,drop g t)).comp hpair
  have hlin : ∀ᶠ i in atTop, (M i : ℝ) ≤ (2*(g t+1)) * p i := by
    filter_upwards [hmatch,hpost.eventually (Iio_mem_nhds (lt_add_one (g t)))] with i hi hmass
    change (T i).peels (j i)+1 = k i at hi
    have H := hread i (j i+1) (hN i)
    rw [he,hi] at H
    change u i (k i) < g t+1 at hmass
    rw [H] at hmass
    have := (div_lt_iff₀ (Nat.cast_pos.mpr (hp i))).mp hmass
    change (((T i).hole (j i+1)).length : ℝ) ≤ _
    linarith
  have hw := eventually_tagged_mesh_postSplit_window (t := t) ha hg halign hu M
    (tendsto_tagged_partial_budget hθ hp hpInf hlin) hε
  filter_upwards [hmatch,hbudget,hw] with i hidx hbnd ⟨hnear,_⟩
  obtain ⟨n,hnN,z,hstop,hstopBound⟩ := exists_markedDaughterStop_of_ownPeel_budget
    (hm i) (T i) (hN i) (hd i) (hn i) (hslot i) hbnd
  refine ⟨n,hnN,z,hstop,fun l hl hln => ?_⟩
  have hmono : Monotone (T i).peels := monotone_nat_of_le_succ (fun q => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right _ _)
  have hlo := hmono hl
  have hhi := (hmono hln).trans hstopBound
  change (T i).peels (j i)+1 = k i at hidx
  rw [he,hidx] at hlo
  rw [hidx] at hhi
  have H := hnear ((T i).peels l - k i) (show (T i).peels l - k i ≤ M i by
    change (T i).peels l ≤ k i + M i at hhi
    omega)
  rw [Nat.add_sub_of_le hlo,hread i l (hln.trans hnN)] at H
  exact H


end GrowthFragmentationMartingales.T68W
