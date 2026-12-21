/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SplitActivation
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels

public section

open Set Filter PlanarMapsGrowthFragmentations
open BGW.StableTrees
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Shift the age path of a whole subtree to its birth, using zero
before the common activation. -/
@[expose] noncomputable def fromBirthPath {E : Type*} [Zero E]
    (b : ℝ≥0) (f : ℝ≥0 → E) (t : ℝ≥0) : E :=
  if b ≤ t then f (t - b) else 0

private noncomputable def birthClockFun (b d : ℝ≥0) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t < b then d / b * t else d + c (t - b)

private theorem birthClockFun_below {b d : ℝ≥0} (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) {t : ℝ≥0} (ht : t < b) : birthClockFun b d c t < d := by
  rw [birthClockFun, ite_eq_left ht]
  have hb : 0 < b := zero_le.trans_lt ht
  simpa only [div_mul_cancel₀ _ hb.ne'] using mul_lt_mul_of_pos_left ht (div_pos hd hb)

private theorem strictMono_birthClockFun {b d : ℝ≥0} (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) : StrictMono (birthClockFun b d c) := by
  intro t s hts
  by_cases hs : s < b
  · simp only [birthClockFun, ite_eq_left hs, ite_eq_left (hts.trans hs)]
    exact mul_lt_mul_of_pos_left hts (div_pos hd (zero_le.trans_lt hs))
  · rw [show birthClockFun b d c s = d + c (s - b) by simp [birthClockFun, hs]]
    by_cases ht : t < b
    · exact (birthClockFun_below hd c ht).trans_le (le_add_of_nonneg_right zero_le)
    · rw [birthClockFun, ite_eq_right ht]
      exact add_lt_add_right (c.strictMono (tsub_lt_tsub_right_of_le (le_of_not_gt ht) hts)) d

private theorem surjective_birthClockFun {b d : ℝ≥0} (hb : 0 < b) (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) : Function.Surjective (birthClockFun b d c) := by
  intro t
  by_cases ht : t < d
  · refine ⟨b / d * t, ?_⟩
    have hlt : b / d * t < b := by
      simpa only [div_mul_cancel₀ _ hd.ne'] using mul_lt_mul_of_pos_left ht (div_pos hb hd)
    rw [birthClockFun, ite_eq_left hlt]
    field_simp
  · refine ⟨b + c.symm (t - d), ?_⟩
    rw [birthClockFun, ite_eq_right (not_lt_of_ge (le_add_of_nonneg_right zero_le)),
      add_tsub_cancel_left, c.apply_symm_apply, add_tsub_cancel_of_le (le_of_not_gt ht)]

private noncomputable def birthClock {b d : ℝ≥0} (hb : 0 < b) (hd : 0 < d)
    (c : ℝ≥0 ≃o ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_birthClockFun hd c).orderIsoOfSurjective _ (surjective_birthClockFun hb hd c)

/-- A positive birth time can move continuously in `J₁`. The time change sends the birth point
exactly to the discrete birth point. -/
theorem j1Tendsto_fromBirthPath {E : Type*} [PseudoMetricSpace E] [Zero E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (h : J1Tendsto f g) {d : ℕ → ℝ≥0} {b : ℝ≥0} (hb : 0 < b)
    (hd : Tendsto d atTop (𝓝 b)) :
    ∃ c : ℕ → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun n t => c n t) id atTop ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun n t => fromBirthPath (d n) (f n) (c n t))
        (fromBirthPath b g) atTop (Iic R)) ∧ ∀ᶠ n in atTop, c n b = d n := by
  obtain ⟨a, ha, hp⟩ := h
  let c (n : ℕ) := if hn : 0 < d n then birthClock hb hn (a n) else a n
  have hdpos : ∀ᶠ n in atTop, 0 < d n := hd.eventually (Ioi_mem_nhds hb)
  have hc (n : ℕ) (hn : 0 < d n) (t : ℝ≥0) : c n t = birthClockFun b (d n) (a n) t := by
    simp only [c, dite_eq_left hn]
    rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff] at ha ⊢
    rw [Metric.tendsto_nhds] at hd
    intro ε hε
    filter_upwards [hdpos, hd (ε / 2) (half_pos hε), ha (ε / 2) (half_pos hε)] with
      n hn hdn han t
    rw [hc n hn, birthClockFun]
    split
    · rename_i ht
      rw [NNReal.dist_eq]
      have hbt : (t : ℝ) ≤ b := by exact_mod_cast ht.le
      have hmul : (t : ℝ) / b ≤ 1 := (div_le_one hb).2 hbt
      have he : (t : ℝ) - (d n : ℝ) / b * t = ((b : ℝ) - d n) * (t / b) := by
        field_simp
      simp only [id_eq, NNReal.coe_mul, NNReal.coe_div]
      rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) / b)]
      have hbound := mul_le_mul_of_nonneg_left hmul (abs_nonneg ((b : ℝ) - d n))
      rw [mul_one] at hbound
      rw [abs_sub_comm (b : ℝ)] at hbound ⊢
      exact hbound.trans_lt ((by simpa only [NNReal.dist_eq] using hdn :
        |(d n : ℝ) - b| < ε / 2).trans (half_lt_self hε))
    · rename_i ht
      have hbt := le_of_not_gt ht
      have ht' : b + (t - b) = t := add_tsub_cancel_of_le hbt
      conv_lhs => arg 1; rw [id_eq, ← ht']
      simp only [NNReal.dist_eq, NNReal.coe_add, id_eq] at hdn han ⊢
      have h₁ := han (t - b)
      have he : (b : ℝ) + (↑(t - b) : ℝ) - (↑(d n) + (↑(a n (t - b)) : ℝ)) =
          ((b : ℝ) - d n) + ((↑(t - b) : ℝ) - a n (t - b)) := by ring
      rw [he]
      exact (abs_add_le ..).trans_lt (by rw [abs_sub_comm (b : ℝ)]; linarith)
  · intro R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hdpos, Metric.tendstoUniformlyOn_iff.mp (hp R) ε hε] with n hn hnear t ht
    rw [hc n hn]
    by_cases hbt : t < b
    · simp [fromBirthPath, hbt.not_ge, (birthClockFun_below hn (a n) hbt).not_ge, hε]
    · have hbt' := le_of_not_gt hbt
      rw [birthClockFun, ite_eq_right hbt, fromBirthPath, fromBirthPath,
        ite_eq_left hbt', ite_eq_left (le_add_of_nonneg_right zero_le), add_tsub_cancel_left]
      exact hnear (t - b) ((tsub_le_self : t - b ≤ t).trans ht)
  · filter_upwards [hdpos] with n hn
    rw [hc n hn, birthClockFun, ite_eq_right (lt_irrefl _), tsub_self]
    have hzero : a n 0 = 0 := (a n).map_bot
    rw [hzero, add_zero]

/-- Use specified coordinate clocks when testing synchronization.
Each common jump is certified by the aligned jump size on those clocks. -/
theorem j1Tendsto_pi_of_aligned_clocks {I : Type*} [Fintype I] [Nonempty I]
    {f : I → ℕ → Path} {g : I → Path} {clock : I → ℕ → ℝ≥0 ≃o ℝ≥0}
    (hf : ∀ i n, IsCadlag (f i n)) (hg : ∀ i, IsCadlag (g i))
    (hc : ∀ i, TendstoUniformly (fun n t => clock i n t) id atTop)
    (hp : ∀ i T, TendstoUniformlyOn (fun n t => f i n (clock i n t)) (g i) atTop (Iic T))
    (hmatch : ∀ i j t, drop (g i) t ≠ 0 → drop (g j) t ≠ 0 →
      ∀ᶠ n in atTop, clock i n t = clock j n t) :
    J1Tendsto (fun n t i => f i n t) (fun t i => g i t) := by
  apply Corollary19Node.j1Tendsto_pi_of_shared_activation hf hg (fun i => ⟨clock i, hc i, hp i⟩)
  intro i j t _ hi hj
  let ε := min |drop (g i) t| |drop (g j) t| / 4
  have hε : 0 < ε := div_pos (lt_min (abs_pos.mpr hi) (abs_pos.mpr hj)) (by norm_num)
  have he₁ : 4 * ε ≤ |drop (g i) t| := by dsimp [ε]; linarith [min_le_left |drop (g i) t| |drop (g j) t|]
  have he₂ : 4 * ε ≤ |drop (g j) t| := by dsimp [ε]; linarith [min_le_right |drop (g i) t| |drop (g j) t|]
  refine ⟨fun n => clock i n t, ε, hε, (hc i).tendsto_at t, ?_⟩
  filter_upwards [hmatch i j t hi hj, Metric.tendstoUniformlyOn_iff.mp (hp i t) ε hε,
    Metric.tendstoUniformlyOn_iff.mp (hp j t) ε hε] with n he hn₁ hn₂
  have hlarge (k : I) (hk : 4 * ε ≤ |drop (g k) t|)
      (hn : ∀ r ∈ Iic t, dist (g k r) (f k n (clock k n r)) < ε) :
      ε < |drop (f k n) (clock k n t)| := by
    have H := K11RankedJumps.aligned_drop_dist_le (hf k n) (hg k) (clock k n) le_rfl (ε := ε)
      fun r hr => by rw [dist_comm]; exact (hn r hr).le
    have H' := abs_sub_abs_le_abs_sub (drop (g k) t) (drop (f k n) (clock k n t))
    rw [abs_sub_comm] at H'
    linarith
  exact ⟨hlarge i he₁ hn₁, he.symm ▸ hlarge j he₂ hn₂⟩

/-- At a retained split the restarted families can contain their own
common internal jumps. Keep each family's clock and synchronize only
the cross-family activation and any shared clocks of the stopped parent. -/
theorem j1Tendsto_join_restarted_families
    {I : Type*} [Fintype I]
    {f : Bool → ℕ → ℝ≥0 → (I → ℝ)} {g : Bool → ℝ≥0 → (I → ℝ)}
    (hf : ∀ b i n, IsCadlag (fun t => f b n t i))
    (hg : ∀ b i, IsCadlag (fun t => g b t i))
    (h : ∀ b, J1Tendsto (f b) (g b))
    {P : ℕ → Path} {Q : Path} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hp : ∀ T, TendstoUniformlyOn (fun n t => P n (c n t)) Q atTop (Iic T))
    {a : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (ha : Tendsto a atTop (𝓝 s))
    (hactivation : ∀ᶠ n in atTop, c n s = a n)
    (hsep : ∀ b b' (i j : I) t, b ≠ b' → t ≠ s →
      drop (fun r => fromBirthPath s (g b) r i) t = 0 ∨
        drop (fun r => fromBirthPath s (g b') r j) t = 0)
    (hparent : ∀ b (i : I) t, t ≠ s →
      drop Q t = 0 ∨ drop (fun r => fromBirthPath s (g b) r i) t = 0) :
    let Y (n : ℕ) (t : ℝ≥0) : Option (Bool × I) → ℝ
      | none => P n t
      | some (b, i) => fromBirthPath (a n) (f b n) t i
    let Z (t : ℝ≥0) : Option (Bool × I) → ℝ
      | none => Q t
      | some (b, i) => fromBirthPath s (g b) t i
    J1Tendsto Y Z := by
  intro Y Z
  choose clock hclock hpath hbirth using fun b => j1Tendsto_fromBirthPath (h b) hs ha
  let C : Option (Bool × I) → ℕ → ℝ≥0 ≃o ℝ≥0
    | none => c
    | some (b, _) => clock b
  apply j1Tendsto_pi_of_aligned_clocks (f := fun i n t => Y n t i) (g := fun i t => Z t i) (clock := C)
  · rintro (_ | ⟨b, i⟩) n
    · exact hP n
    · have he : (fun t => fromBirthPath (a n) (f b n) t i) =
          Corollary19Node.fromBirth (a n) (fun t => f b n t i) := by
        funext t
        by_cases ht : a n ≤ t <;> simp [fromBirthPath, Corollary19Node.fromBirth, ht]
      exact he ▸ Corollary19Node.isCadlag_fromBirth _ (hf b i n)
  · rintro (_ | ⟨b, i⟩)
    · exact hQ
    · have he : (fun t => fromBirthPath s (g b) t i) =
          Corollary19Node.fromBirth s (fun t => g b t i) := by
        funext t
        by_cases ht : s ≤ t <;> simp [fromBirthPath, Corollary19Node.fromBirth, ht]
      exact he ▸ Corollary19Node.isCadlag_fromBirth _ (hg b i)
  · rintro (_ | ⟨b, i⟩)
    · exact hc
    · exact hclock b
  · rintro (_ | ⟨b, i⟩) T
    · exact hp T
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hpath b T) ε hε] with n hn t ht
      exact (dist_pi_lt_iff hε).mp (hn t ht) i
  · intro i j t hi hj
    by_cases ht : t = s
    · subst t
      have H (i : Option (Bool × I)) : ∀ᶠ n in atTop, C i n s = a n := by
        cases i with
        | none => exact hactivation
        | some i => exact hbirth i.1
      filter_upwards [H i, H j] with n hi hj
      exact hi.trans hj.symm
    · rcases i with _ | ⟨b, i⟩ <;> rcases j with _ | ⟨b', j⟩
      · exact Eventually.of_forall fun _ => rfl
      · rcases hparent b' j t ht with h | h
        · exact (hi h).elim
        · exact (hj h).elim
      · rcases hparent b i t ht with h | h
        · exact (hj h).elim
        · exact (hi h).elim
      · by_cases he : b = b'
        · subst b'
          exact Eventually.of_forall fun _ => rfl
        · rcases hsep b b' i j t he ht with h | h
          · exact (hi h).elim
          · exact (hj h).elim

/-- The successor-depth readout consists of the root and two copies of
the previous-depth readout, indexed by the first bit. -/
@[expose] def cutoffAddresses_succ_equiv (D : ℕ) :
    cutoffAddresses (D + 1) ≃ Option (Bool × cutoffAddresses D) where
  toFun := fun ⟨u, hu⟩ =>
    match u with
    | [] => none
    | b :: v => some (b, ⟨v, (mem_cutoffAddresses_iff D).mpr (by
        have h := (mem_cutoffAddresses_iff (D + 1)).mp hu
        simpa only [List.length_cons, Nat.add_le_add_iff_right] using h)⟩)
  invFun
    | none => ⟨[], (mem_cutoffAddresses_iff _).mpr (Nat.zero_le _)⟩
    | some (b, v) => ⟨b :: v.val, (mem_cutoffAddresses_iff _).mpr
        (Nat.succ_le_succ ((mem_cutoffAddresses_iff _).mp v.property))⟩
  left_inv := by
    rintro ⟨_ | ⟨b, u⟩, hu⟩ <;> rfl
  right_inv := by
    rintro (_ | ⟨b, u⟩) <;> rfl

theorem cutoffAddresses_succ_equiv_symm_none_val (D : ℕ) :
    ((cutoffAddresses_succ_equiv D).symm none).val = [] := rfl

theorem cutoffAddresses_succ_equiv_symm_some_val (D : ℕ) (b : Bool) (a : cutoffAddresses D) :
    ((cutoffAddresses_succ_equiv D).symm (some (b, a))).val = b :: a.val := rfl

/-- Reindex the synchronized split by the actual binary readout
coordinates used in the successor-depth law. -/
theorem j1Tendsto_cutoffAddresses_succ_of_restarts
    (D : ℕ)
    {f : Bool → ℕ → ℝ≥0 → (cutoffAddresses D → ℝ)}
    {g : Bool → ℝ≥0 → (cutoffAddresses D → ℝ)}
    (hf : ∀ b i n, IsCadlag (fun t => f b n t i))
    (hg : ∀ b i, IsCadlag (fun t => g b t i))
    (h : ∀ b, J1Tendsto (f b) (g b))
    {P : ℕ → Path} {Q : Path} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hp : ∀ T, TendstoUniformlyOn (fun n t => P n (c n t)) Q atTop (Iic T))
    {a : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (ha : Tendsto a atTop (𝓝 s))
    (hactivation : ∀ᶠ n in atTop, c n s = a n)
    (hsep : ∀ b b' (i j : cutoffAddresses D) t, b ≠ b' → t ≠ s →
      drop (fun r => fromBirthPath s (g b) r i) t = 0 ∨
        drop (fun r => fromBirthPath s (g b') r j) t = 0)
    (hparent : ∀ b (i : cutoffAddresses D) t, t ≠ s →
      drop Q t = 0 ∨ drop (fun r => fromBirthPath s (g b) r i) t = 0)
    {Y : ℕ → ℝ≥0 → (cutoffAddresses (D + 1) → ℝ)}
    {Z : ℝ≥0 → (cutoffAddresses (D + 1) → ℝ)}
    (hY : ∀ n t i, Y n t ((cutoffAddresses_succ_equiv D).symm i) =
      (match i with | none => P n t | some (b, j) => fromBirthPath (a n) (f b n) t j))
    (hZ : ∀ t i, Z t ((cutoffAddresses_succ_equiv D).symm i) =
      (match i with | none => Q t | some (b, j) => fromBirthPath s (g b) t j)) :
    J1Tendsto Y Z := by
  let e := cutoffAddresses_succ_equiv D
  obtain ⟨clock, hclock, hlim⟩ := j1Tendsto_join_restarted_families hf hg h hP hQ hc hp hs ha
    hactivation hsep hparent
  refine ⟨clock, hclock, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim T) ε hε] with n hn t ht
  apply (dist_pi_lt_iff hε).mpr
  intro i
  have H := (dist_pi_lt_iff hε).mp (hn t ht) (e i)
  rw [← e.symm_apply_apply i, hZ, hY]
  cases he : e i with
  | none => simpa only [he] using H
  | some p =>
    obtain ⟨b, j⟩ := p
    simpa only [he] using H

/-- A stopped parent has a positive mass margin before activation.
Every clock witnessing convergence of such parent paths must
eventually send the limit activation to the discrete activation. -/
theorem eventually_aligned_of_stopped_parent
    {P : ℕ → Path} {Q : Path} {a : ℕ → ℝ≥0} {s : ℝ≥0}
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {b : ℝ} (hb : 0 < b)
    (hp : TendstoUniformlyOn (fun n t => P n (c n t)) Q atTop (Iic s))
    (hQlive : ∀ t < s, b ≤ Q t) (hQstop : Q s = 0)
    (hPlive : ∀ᶠ n in atTop, ∀ t < a n, b ≤ P n t)
    (hPstop : ∀ᶠ n in atTop, P n (a n) = 0) :
    ∀ᶠ n in atTop, c n s = a n := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp b hb, hPlive, hPstop]
    with n hn hlive hstop
  apply le_antisymm
  · by_contra! h
    let r := (c n).symm (a n)
    have hrs : r < s := (c n).lt_iff_lt.mp (by simpa only [r, OrderIso.apply_symm_apply] using h)
    have he : c n r = a n := (c n).apply_symm_apply _
    have H := hn r hrs.le
    rw [he, hstop, Real.dist_eq, sub_zero, abs_of_nonneg (hb.le.trans (hQlive r hrs))] at H
    exact (hQlive r hrs).not_gt H
  · by_contra! h
    have H := hn s (show s ∈ Iic s from le_rfl)
    rw [hQstop, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hb.le.trans (hlive _ h))] at H
    exact (hlive _ h).not_gt H

/-- After a retained double split the parent path is zero, and before
the split both restarted families are zero. Only cross-branch
separation after activation is needed for the successor-depth clock. -/
theorem j1Tendsto_cutoffAddresses_succ_of_stopped_parent
    (D : ℕ)
    {f : Bool → ℕ → ℝ≥0 → (cutoffAddresses D → ℝ)}
    {g : Bool → ℝ≥0 → (cutoffAddresses D → ℝ)}
    (hf : ∀ b i n, IsCadlag (fun t => f b n t i))
    (hg : ∀ b i, IsCadlag (fun t => g b t i))
    (h : ∀ b, J1Tendsto (f b) (g b))
    {P : ℕ → Path} {Q : Path} (hP : ∀ n, IsCadlag (P n)) (hQ : IsCadlag Q)
    (hlim : J1Tendsto P Q)
    {a : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (ha : Tendsto a atTop (𝓝 s))
    {b : ℝ} (hb : 0 < b)
    (hQlive : ∀ t < s, b ≤ Q t) (hQstop : ∀ t ≥ s, Q t = 0)
    (hPlive : ∀ᶠ n in atTop, ∀ t < a n, b ≤ P n t)
    (hPstop : ∀ᶠ n in atTop, P n (a n) = 0)
    (hsep : ∀ (i j : cutoffAddresses D) t, s < t →
      drop (fun r => fromBirthPath s (g false) r i) t = 0 ∨
        drop (fun r => fromBirthPath s (g true) r j) t = 0)
    {Y : ℕ → ℝ≥0 → (cutoffAddresses (D + 1) → ℝ)}
    {Z : ℝ≥0 → (cutoffAddresses (D + 1) → ℝ)}
    (hY : ∀ n t i, Y n t ((cutoffAddresses_succ_equiv D).symm i) =
      (match i with | none => P n t | some (b, j) => fromBirthPath (a n) (f b n) t j))
    (hZ : ∀ t i, Z t ((cutoffAddresses_succ_equiv D).symm i) =
      (match i with | none => Q t | some (b, j) => fromBirthPath s (g b) t j)) :
    J1Tendsto Y Z := by
  obtain ⟨clock, hc, hp⟩ := hlim
  have ha' := eventually_aligned_of_stopped_parent hb (hp s) hQlive (hQstop s le_rfl) hPlive hPstop
  have hbefore (b : Bool) (i : cutoffAddresses D) {t : ℝ≥0} (ht : t < s) :
      drop (fun r => fromBirthPath s (g b) r i) t = 0 := by
    have hv (r : ℝ≥0) (hr : r < s) : fromBirthPath s (g b) r i = 0 := by
      simp only [fromBirthPath, ite_eq_right (not_le_of_gt hr), Pi.zero_apply]
    have H : Tendsto (fun r => fromBirthPath s (g b) r i) (𝓝[<] t) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with r hr
      exact (hv r hr).symm
    by_cases ht₀ : t = 0
    · simp [ht₀, drop, leftLim_eq_of_isBot isBot_zero]
    · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero ht₀⟩
      rw [drop, leftLim_eq_of_tendsto H, hv t ht, sub_self]
  have hafter {t : ℝ≥0} (ht : s < t) : drop Q t = 0 := by
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, ht⟩
    have H : Tendsto Q (𝓝[<] t) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with r hr
      exact (hQstop r hr.le).symm
    rw [drop, leftLim_eq_of_tendsto H, hQstop t ht.le, sub_self]
  refine j1Tendsto_cutoffAddresses_succ_of_restarts D hf hg h hP hQ hc hp hs ha ha' ?_ ?_ hY hZ
  · intro l r i j t hne hts
    rcases lt_or_gt_of_ne hts with ht | ht
    · exact Or.inl (hbefore l i ht)
    · cases l <;> cases r
      · exact (hne rfl).elim
      · exact hsep i j t ht
      · exact (hsep j i t ht).symm
      · exact (hne rfl).elim
  · intro l i t hts
    rcases lt_or_gt_of_ne hts with ht | ht
    · exact Or.inr (hbefore l i ht)
    · exact Or.inl (hafter ht)

end GrowthFragmentationMartingales.T68R
