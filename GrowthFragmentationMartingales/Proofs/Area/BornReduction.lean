/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.RealTime

/-! # Reduction of part (i) of Theorem 3.7 (`T3`) to the born birth weights

Part (i) at a fixed time `t` holds as soon as, for every generation `n`, the birth weight of the
generation-`n` cells born by `t` is determined up to null sets by the enriched past at `t`.

1. Pathwise, with the area measure `𝒜`: the descendants of the depth-`k` cells unborn at `t`
   are unborn, so any subsequential limit of the born birth weights is at most
   `𝒜(b_{ℓ(k)} ≤ t)`, and letting `k → ∞`, at most `𝒜(b_ℓ ≤ t)`.
2. Under the measurability assumption, the finite cut identity shows that the born birth weights
   converge in `L¹` to the projection of the born area on the enriched past. An almost surely
   convergent subsequence and step 1 bound that projection by the born area. Equality of the
   means gives equality almost surely.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N20

/-! ### A pathwise upper bound for the born birth weights -/

theorem measure_univ_eq_tsum_leafCylinder (A : Measure (ℕ → ℕ)) (k : ℕ) :
    A univ = ∑' u : {u : Ulam // u.length = k}, A (leafCylinder u.val) := by
  have he : (univ : Set (ℕ → ℕ)) = ⋃ u : {u : Ulam // u.length = k}, leafCylinder u.val := by
    ext ℓ
    simp only [mem_univ, mem_iUnion, true_iff]
    exact ⟨⟨leafAncestor ℓ k, leafAncestor_length ℓ k⟩, by simp [leafCylinder]⟩
  rw [he]
  refine measure_iUnion ?_ (fun u => measurableSet_leafCylinder u.val)
  intro u v huv
  refine Set.disjoint_left.mpr fun ℓ hu hv => huv (Subtype.ext ?_)
  change leafAncestor ℓ u.val.length = u.val at hu
  change leafAncestor ℓ v.val.length = v.val at hv
  rw [u.property] at hu
  rw [v.property] at hv
  exact hu.symm.trans hv

/-- The descendants at relative depth `n` of the depth-`k` cells unborn at `t` are unborn. -/
theorem tsum_unborn_subtree_le (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0)
    (k n : ℕ) :
    (∑' u : {u : Ulam // u.length = k}, if (t : ℝ≥0∞) < birthTime α x y l u then
      genSum α (initialSize α x y l u) (fun v => y (v ++ u)) (fun v => l (v ++ u)) q n else 0) ≤
      unbornBirthMass α x q y l t (n + k) := by
  classical
  have hb (u v : Ulam) : birthTime α x y l u ≤ birthTime α x y l (v ++ u) := by
    rw [birthTime_subtree]
    exact le_self_add
  let e : {u : Ulam // u.length = k} × {v : Ulam // v.length = n} →
      {w : Ulam // w.length = n + k} := fun p => ⟨p.2.1 ++ p.1.1, by simp [p.1.2, p.2.2]⟩
  have he : Function.Injective e := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h
    have h' : v ++ u = v' ++ u' := congrArg Subtype.val h
    obtain ⟨h₁, h₂⟩ := List.append_inj' h' (hu.trans hu'.symm)
    subst h₁
    subst h₂
    rfl
  let g (w : {w : Ulam // w.length = n + k}) : ℝ≥0∞ :=
    if (t : ℝ≥0∞) < birthTime α x y l w then N20.birthWeight q (cell α x y l w 0) else 0
  calc
    _ = ∑' p : {u : Ulam // u.length = k} × {v : Ulam // v.length = n},
        (if (t : ℝ≥0∞) < birthTime α x y l p.1 then
          N20.birthWeight q (cell α x y l (p.2.1 ++ p.1.1) 0) else 0) := by
      refine Eq.trans ?_ (ENNReal.tsum_prod (f := fun (u : {u : Ulam // u.length = k})
        (v : {v : Ulam // v.length = n}) => if (t : ℝ≥0∞) < birthTime α x y l u then
          N20.birthWeight q (cell α x y l (v.1 ++ u.1) 0) else 0)).symm
      refine tsum_congr fun u => ?_
      by_cases hu : (t : ℝ≥0∞) < birthTime α x y l u
      · simp only [hu, ite_true]
        unfold genSum
        refine tsum_congr fun v => ?_
        rw [cell_subtree]
        rfl
      · simp [hu]
    _ ≤ ∑' p, g (e p) := ENNReal.tsum_le_tsum fun p => by
      by_cases hp : (t : ℝ≥0∞) < birthTime α x y l p.1
      · have hp' : (t : ℝ≥0∞) < birthTime α x y l (p.2.1 ++ p.1.1) := hp.trans_le (hb _ _)
        simp [g, e, hp, hp']
      · simp [hp]
    _ ≤ ∑' w, g w := ENNReal.tsum_comp_le_tsum_of_injective he g
    _ = _ := rfl

/-- Along any subsequence where they converge, the birth weights of a generation born by `t`
have a limit bounded by the area of the leaves born by `t`. -/
theorem le_measure_born_of_tendsto {α x m : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    {A : Measure (ℕ → ℕ)} [IsFiniteMeasure A] (hA : IsAreaMeasure α x y l m A) (t : ℝ≥0)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {V : ℝ≥0∞}
    (hV : Tendsto (fun j => bornBirthMass α x m y l t (φ j)) atTop (𝓝 V)) :
    V ≤ A {ℓ | leafBirthTime α x y l ℓ ≤ t} := by
  classical
  have hsub := (isAreaMeasure_iff_subtree α x m y l A).mp hA
  have hG : Tendsto (fun n => genSum α x y l m n) atTop (𝓝 (A univ)) := by
    have h0 := hsub []
    have he : leafCylinder [] = univ := by ext ℓ; simp [leafCylinder, leafAncestor]
    simpa only [initialSize, List.append_nil, he] using h0
  refine ge_of_tendsto (tendsto_measure_bornCylinderEvent A α x y l t)
    (Eventually.of_forall fun k => ?_)
  let a (u : {u : Ulam // u.length = k}) (n : ℕ) : ℝ≥0∞ :=
    if (t : ℝ≥0∞) < birthTime α x y l u then
      genSum α (initialSize α x y l u) (fun v => y (v ++ u)) (fun v => l (v ++ u)) m n else 0
  let c (u : {u : Ulam // u.length = k}) : ℝ≥0∞ :=
    if (t : ℝ≥0∞) < birthTime α x y l u then A (leafCylinder u.val) else 0
  have ha (u : {u : Ulam // u.length = k}) : Tendsto (a u) atTop (𝓝 (c u)) := by
    by_cases hu : (t : ℝ≥0∞) < birthTime α x y l u
    · simpa only [a, c, hu, ite_true] using hsub u.val
    · simpa only [a, c, hu, ite_false] using tendsto_const_nhds
  have hVL : V + ∑' u, c u ≤ A univ := by
    rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup]
    refine iSup_le fun F => ?_
    have hlim : Tendsto (fun j => bornBirthMass α x m y l t (φ j) + ∑ u ∈ F, a u (φ j - k))
        atTop (𝓝 (V + ∑ u ∈ F, c u)) :=
      hV.add (tendsto_finsetSum F fun u _ => (ha u).comp ((tendsto_sub_atTop_nat k).comp hφ))
    refine le_of_tendsto_of_tendsto hlim (hG.comp hφ) ?_
    filter_upwards [hφ.eventually_ge_atTop k] with j hj
    have hj' : φ j - k + k = φ j := Nat.sub_add_cancel hj
    calc
      _ ≤ bornBirthMass α x m y l t (φ j) + ∑' u, a u (φ j - k) :=
        add_le_add le_rfl (ENNReal.sum_le_tsum F)
      _ ≤ bornBirthMass α x m y l t (φ j) + unbornBirthMass α x m y l t (φ j) := by
        refine add_le_add le_rfl ?_
        have := tsum_unborn_subtree_le α x m y l t k (φ j - k)
        rwa [hj'] at this
      _ = genSum α x y l m (φ j) := by
        rw [add_comm, unborn_add_born_eq_genSum]
  have hsplit : A univ = A (bornCylinderEvent α x y l t k) + ∑' u, c u := by
    rw [measure_univ_eq_tsum_leafCylinder A k, ← bornAreaAtDepth_eq_measure hA t k,
      bornAreaAtDepth, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    have hd : descendantMass α x m y l u = A (leafCylinder u.val) := (hsub u.val).liminf_eq
    by_cases hu : birthTime α x y l u ≤ t
    · simp [c, hu, not_lt.mpr hu, hd]
    · simp [c, hu, not_le.mp hu]
  have hfin : ∑' u, c u ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top A univ) ?_
    rw [hsplit]
    exact le_add_self
  rw [hsplit] at hVL
  exact (ENNReal.add_le_add_iff_right hfin).mp hVL

/-! ### Reduction of part (i) to the measurability of the born birth weights -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- If each generation's birth weight born by `t` is determined, up to null sets, by the enriched
past at `t`, then so is the area of the leaves born by `t`. -/
theorem condExp_bornArea_eq_of_measurable (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) (t : ℝ≥0)
    (hmeas : ∀ n, AEStronglyMeasurable[enrichedFiltration α x ξ ζ t]
      (fun w => (bornBirthMass α x m (ξ w) (ζ w) t n).toReal) μ) :
    μ[fun w => (bornArea α x m (ξ w) (ζ w) t).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => (bornArea α x m (ξ w) (ζ w) t).toReal := by
  have := (h.isDriver []).isProbabilityMeasure
  have hq : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hle := enrichedFiltration_le h α x t
  let Z (w : Ω) := (genLimit α x (ξ w) (ζ w) m).toReal
  let Ar (w : Ω) := (bornArea α x m (ξ w) (ζ w) t).toReal
  let P (w : Ω) := (popSum α x (ξ w) (ζ w) m t).toReal
  let G (n : ℕ) (w : Ω) := (genSum α x (ξ w) (ζ w) m n).toReal
  let Bn (n : ℕ) (w : Ω) := (bornBirthMass α x m (ξ w) (ζ w) t n).toReal
  let Lc (n : ℕ) (w : Ω) := (liveCutMass α x m (ξ w) (ζ w) t n).toReal
  let V := μ[Ar | enrichedFiltration α x ξ ζ t]
  -- Integrability.
  have hZm : Measurable fun w => genLimit α x (ξ w) (ζ w) m := measurable_genLimit h α x m
  have hfinZ : (∫⁻ w, genLimit α x (ξ w) (ζ w) m ∂μ) ≠ ⊤ := by
    rw [lintegral_genLimit_lower h ha hm hx]; exact ENNReal.ofReal_ne_top
  have iZ : Integrable Z μ := integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hfinZ
  have hArm := measurable_bornArea h α x m t
  have hfinAr : (∫⁻ w, bornArea α x m (ξ w) (ζ w) t ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfinZ (lintegral_mono_ae ?_)
    filter_upwards [hA, ae_bornArea_eq_measure h hq ha.1 hx hA] with w hw he
    rw [he t, ← areaMeasure_univ_eq_genLimit hw]
    exact measure_mono (subset_univ _)
  have iAr : Integrable Ar μ := integrable_toReal_of_lintegral_ne_top hArm.aemeasurable hfinAr
  have hGm (n : ℕ) := measurable_genSum h α x m n
  have hfinG (n : ℕ) : (∫⁻ w, genSum α x (ξ w) (ζ w) m n ∂μ) ≠ ⊤ := by
    rw [N19.lintegral_genSum h hq ha.1 hx α n]; exact ENNReal.ofReal_ne_top
  have iG (n : ℕ) : Integrable (G n) μ :=
    integrable_toReal_of_lintegral_ne_top (hGm n).aemeasurable (hfinG n)
  have hBle (n : ℕ) (w : Ω) : bornBirthMass α x m (ξ w) (ζ w) t n ≤ genSum α x (ξ w) (ζ w) m n :=
    (le_add_self).trans_eq (unborn_add_born_eq_genSum α x m (ξ w) (ζ w) t n)
  have hBm (n : ℕ) := measurable_bornBirthMass h α x m t n
  have iB (n : ℕ) : Integrable (Bn n) μ := integrable_toReal_of_lintegral_ne_top
    (hBm n).aemeasurable (ne_top_of_le_ne_top (hfinG n) (lintegral_mono (hBle n)))
  have hPm := measurable_popSum h α x m t
  have hfinP : (∫⁻ w, popSum α x (ξ w) (ζ w) m t ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hq ha.1 hx t)
  have hLm (n : ℕ) : Measurable fun w => liveCutMass α x m (ξ w) (ζ w) t n :=
    (measurable_liveCutMass t n).mono hle le_rfl
  have hfinL (n : ℕ) : (∫⁻ w, liveCutMass α x m (ξ w) (ζ w) t n ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinP (lintegral_mono fun w => liveCutMass_le_popSum α x m _ _ t n)
  -- The conditional identities.
  have e2 := condExp_genLimit_eq_condExp_bornArea_add_popSum h ha hm hx t hA
  have hpt (n : ℕ) : (fun w => Bn n w - V w) =ᵐ[μ]
      fun w => μ[fun w => G n w - Z w | enrichedFiltration α x ξ ζ t] w + (P w - Lc n w) := by
    filter_upwards [condExp_genSum_eq_liveCutMass_add h hq ha.1 hx t n,
      condExp_of_aestronglyMeasurable' hle (hmeas n) (iB n), e2,
      condExp_sub (iG n) iZ (enrichedFiltration α x ξ ζ t)] with w h₁ h₂ h₃ h₄
    have h₄' : μ[fun w => G n w - Z w | enrichedFiltration α x ξ ζ t] w =
        μ[G n | enrichedFiltration α x ξ ζ t] w - μ[Z | enrichedFiltration α x ξ ζ t] w := h₄
    have h₁' : μ[G n | enrichedFiltration α x ξ ζ t] w =
        Lc n w + μ[Bn n | enrichedFiltration α x ξ ζ t] w := h₁
    have h₂' : μ[Bn n | enrichedFiltration α x ξ ζ t] w = Bn n w := h₂
    have h₃' : μ[Z | enrichedFiltration α x ξ ζ t] w = V w + P w := h₃
    rw [h₄', h₁', h₂', h₃']
    ring
  -- `L¹` convergence of the born birth weights to the conditional born area.
  have hlive : Tendsto (fun n => ∫⁻ w, liveCutMass α x m (ξ w) (ζ w) t n ∂μ) atTop
      (𝓝 (∫⁻ w, popSum α x (ξ w) (ζ w) m t ∂μ)) := by
    have hmono : Monotone fun n (w : Ω) => liveCutMass α x m (ξ w) (ζ w) t n :=
      fun n n' hnn' w => ENNReal.tsum_le_tsum fun u => by
        by_cases hu : u.length < n
        · simp [hu, hu.trans_le hnn']
        · simp [hu]
    have hsup (w : Ω) : ⨆ n, liveCutMass α x m (ξ w) (ζ w) t n = popSum α x (ξ w) (ζ w) m t :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab => hmono hab w)
        (tendsto_liveCutMass α x m (ξ w) (ζ w) t)
    have h₁ : ∫⁻ w, popSum α x (ξ w) (ζ w) m t ∂μ =
        ⨆ n, ∫⁻ w, liveCutMass α x m (ξ w) (ζ w) t n ∂μ := by
      rw [← lintegral_iSup hLm hmono]
      exact lintegral_congr fun w => (hsup w).symm
    rw [h₁]
    exact tendsto_atTop_iSup fun n n' hnn' => lintegral_mono (hmono hnn')
  have hbound (n : ℕ) : eLpNorm (fun w => Bn n w - V w) 1 μ ≤
      (∫⁻ w, ‖G n w - Z w‖ₑ ∂μ) + ((∫⁻ w, popSum α x (ξ w) (ζ w) m t ∂μ) -
        ∫⁻ w, liveCutMass α x m (ξ w) (ζ w) t n ∂μ) := by
    rw [eLpNorm_congr_ae (hpt n)]
    refine (eLpNorm_add_le (f := μ[fun w => G n w - Z w | enrichedFiltration α x ξ ζ t])
      (g := fun w => P w - Lc n w) le_rfl).trans ?_
    refine add_le_add ?_ ?_
    · refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans_eq ?_
      exact eLpNorm_one_eq_lintegral_enorm ((iG n).sub iZ).aestronglyMeasurable
    · rw [eLpNorm_one_eq_lintegral_enorm (show AEStronglyMeasurable (fun w => P w - Lc n w) μ from
        (hPm.ennreal_toReal.sub (hLm n).ennreal_toReal).aestronglyMeasurable),
        ← lintegral_sub (hLm n) (hfinL n)
          (ae_of_all _ fun w => liveCutMass_le_popSum α x m _ _ t n)]
      refine lintegral_mono fun w => ?_
      by_cases htop : popSum α x (ξ w) (ζ w) m t = ⊤
      · by_cases hl : liveCutMass α x m (ξ w) (ζ w) t n = ⊤
        · simp [P, Lc, htop, hl]
        · rw [htop, ENNReal.top_sub hl]
          exact le_top
      · have hlw := liveCutMass_le_popSum α x m (ξ w) (ζ w) t n
        change ‖(popSum α x (ξ w) (ζ w) m t).toReal -
          (liveCutMass α x m (ξ w) (ζ w) t n).toReal‖ₑ ≤ _
        rw [← ENNReal.toReal_sub_of_le hlw htop, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.sub_ne_top htop)]
  have hL1 : Tendsto (fun n => eLpNorm (fun w => Bn (n + 1) w - V w) 1 μ) atTop (𝓝 0) := by
    have hg : Tendsto (fun n => ∫⁻ w, ‖G (n + 1) w - Z w‖ₑ ∂μ) atTop (𝓝 0) :=
      tendsto_genMartingale_l1_lower h (α := α) ha hm hx
    have hd : Tendsto (fun n => (∫⁻ w, popSum α x (ξ w) (ζ w) m t ∂μ) -
        ∫⁻ w, liveCutMass α x m (ξ w) (ζ w) t (n + 1) ∂μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds
        (hlive.comp (tendsto_add_atTop_nat 1)) (Or.inl hfinP)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hg.add hd) (fun _ => zero_le) fun n => hbound (n + 1)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n => Bn (n + 1))
    (g := V) one_ne_zero hL1).exists_seq_tendsto_ae
  -- The limit is bounded by the born area.
  have hVle : V ≤ᵐ[μ] Ar := by
    filter_upwards [hae, hA, ae_bornArea_eq_measure h hq ha.1 hx hA,
      ae_genMartingale_tendsto_genLimit h (α := α) hq ha.1 hx,
      ae_all_iff.mpr fun n => ae_lt_top (hGm n) (hfinG n)] with w hw hAw hbw hZw hfw
    have hfinA : IsFiniteMeasure (A w) :=
      ⟨by rw [areaMeasure_univ_eq_genLimit hAw]; exact hZw.1.lt_top⟩
    have hBfin (n : ℕ) : bornBirthMass α x m (ξ w) (ζ w) t n ≠ ⊤ :=
      ne_top_of_le_ne_top (hfw n).ne (hBle n w)
    have hconv : Tendsto (fun i => bornBirthMass α x m (ξ w) (ζ w) t (ns i + 1)) atTop
        (𝓝 (ENNReal.ofReal (V w))) := by
      refine ((ENNReal.continuous_ofReal.tendsto _).comp hw).congr fun i => ?_
      exact ENNReal.ofReal_toReal (hBfin _)
    have hφ : Tendsto (fun i => ns i + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hns.tendsto_atTop
    have hle' := le_measure_born_of_tendsto hAw t hφ hconv
    rw [← hbw t] at hle'
    have hbtop : bornArea α x m (ξ w) (ζ w) t ≠ ⊤ := by
      rw [hbw t]
      exact measure_ne_top _ _
    exact (ENNReal.ofReal_le_iff_le_toReal hbtop).mp hle'
  -- Equal means force equality.
  have hint : ∫ w, (Ar w - V w) ∂μ = 0 := by
    rw [integral_sub iAr integrable_condExp, integral_condExp hle, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hVle.mono fun w hw => sub_nonneg.mpr hw)
    (iAr.sub integrable_condExp)).mp hint
  filter_upwards [hz] with w hw
  have hw' : Ar w - V w = 0 := hw
  change V w = Ar w
  linarith

/-- Part (i) of Theorem 3.7 (`T3`) at a fixed time, under measurability of the born birth
weights in the enriched past. -/
theorem condExp_genLimit_eq_area_add_popSum_of_measurable (h : IsCellDriving c ξ ζ μ)
    {α x m p : ℝ} (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) (t : ℝ≥0)
    (hmeas : ∀ n, AEStronglyMeasurable[enrichedFiltration α x ξ ζ t]
      (fun w => (bornBirthMass α x m (ξ w) (ζ w) t n).toReal) μ) :
    μ[fun w => (genLimit α x (ξ w) (ζ w) m).toReal | enrichedFiltration α x ξ ζ t] =ᵐ[μ]
      fun w => (A w {l | leafBirthTime α x (ξ w) (ζ w) l ≤ t}).toReal +
        (popSum α x (ξ w) (ζ w) m t).toReal := by
  filter_upwards [condExp_genLimit_eq_condExp_bornArea_add_popSum h ha hm hx t hA,
    condExp_bornArea_eq_of_measurable h ha hm hx hA t hmeas,
    ae_bornArea_eq_measure h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx hA] with w h₁ h₂ h₃
  rw [h₁, h₂, h₃ t]

end GrowthFragmentationMartingales.N26
