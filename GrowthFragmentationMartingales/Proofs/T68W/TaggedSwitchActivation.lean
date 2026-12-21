/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SplitActivation

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling Corollary19Node BGW.Skorokhod
open scoped NNReal ENNReal Topology

namespace GrowthFragmentationMartingales.T68W

open T68R

/-- At a freeze of the tagged daughter, concatenate the tagged prefix
and the ordinary restart within the same coordinate, using the matched
activation as the seam. -/
theorem j1Tendsto_tagged_prefix_then_ordinary_restart
    {P : ℕ → Path} {Q : Path} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {clock : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => clock n t) id atTop)
    (hp : ∀ T, TendstoUniformlyOn (fun n t => P n (clock n t)) Q atTop (Iic T))
    {f : ℕ → Path} {g : Path}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (hfg : J1Tendsto f g)
    {d : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (hd : Tendsto d atTop (𝓝 s))
    (hmatch : ∀ᶠ n in atTop, clock n s = d n) :
    J1Tendsto (fun n t => if t < d n then P n t else f n (t - d n))
      (fun t => if t < s then Q t else g (t - s)) := by
  let F : Bool → ℕ → Path := fun i => if i then fun _ _ => 0 else f
  let G : Bool → Path := fun i => if i then fun _ => 0 else g
  have hconst : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)) := continuous_const.isCadlag
  have hF (i n) : IsCadlag (F i n) := by cases i; exact hf n; exact hconst
  have hG (i) : IsCadlag (G i) := by cases i; exact hg; exact hconst
  have hFG (i) : J1Tendsto (F i) (G i) := by
    cases i
    · exact hfg
    · refine ⟨fun _ => OrderIso.refl _, ?_, fun _ => ?_⟩
      · rw [Metric.tendstoUniformly_iff]
        exact fun ε hε => Eventually.of_forall fun _ _ => by simpa only [OrderIso.refl_apply, id_eq, dist_self]
      · rw [Metric.tendstoUniformlyOn_iff]
        exact fun ε hε => Eventually.of_forall fun _ _ _ => by simpa only [F, G, ite_true, dist_self]
  have hzero (t : ℝ≥0) : fromBirth s (G true) t = 0 := by
    simp [fromBirth, G]
  have hs₀ (t : ℝ≥0) : drop (fromBirth s (G true)) t = 0 := by
    have H : fromBirth s (G true) = fun _ => 0 := funext hzero
    rw [H, drop, sub_zero]
    by_cases h : t = 0
    · rw [h, leftLim_eq_of_isBot isBot_zero]
    · let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h⟩
      exact leftLim_eq_of_tendsto tendsto_const_nhds
  have H := j1Tendsto_stopped_parent_and_two_restarts hP hQ hc hp hF hG hFG hs hd hmatch
    (fun t _ => Or.inr (hs₀ t))
  let Z (t : ℝ≥0) : Option Bool → ℝ
    | none => if t < s then Q t else 0
    | some i => fromBirth s (G i) t
  change J1Tendsto _ Z at H
  have hZ : IsCadlag Z := by
    apply Lemma17Node.isCadlag_pi_paths
    intro i
    cases i with
    | none => simpa only [Z, ENNReal.coe_lt_coe] using isCadlag_eraseAt hQ s
    | some i => exact isCadlag_fromBirth _ (hG i)
  have J := H.comp_continuous hZ
    (g := fun w : Option Bool → ℝ => w none + w (some false)) (by fun_prop)
  have he (τ : ℝ≥0) (p f : Path) (t : ℝ≥0) :
      ((if t < τ then p t else 0) + fromBirth τ f t) =
        if t < τ then p t else f (t-τ) := by
    by_cases h : t < τ
    · simp [h, fromBirth, h.not_ge]
    · simp [h, fromBirth, le_of_not_gt h]
  simpa only [Z, F, G, Bool.false_eq_true, ite_false, he] using J

end GrowthFragmentationMartingales.T68W
