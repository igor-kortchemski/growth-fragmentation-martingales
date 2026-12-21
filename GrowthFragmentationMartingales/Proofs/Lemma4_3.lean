/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import GrowthFragmentationMartingales.Proofs.S42.EntranceSummability

/-!
# Proof of `Lemma4_3`

## Plan (Lemma 4.3, Corollaries 4.4 and 4.5)

**Lemma 4.3.** Write `F_q(𝐗(t)) = Z(t)^q + ∑_{b_j ≤ t} F_q(𝐗^{(j)}(t - b_j))`, the Eve term plus
the populations of the subtrees of the Eve daughters (`N28.popSumE_eq`). Each subtree is an
ordinary cell system started from the daughter's size `z_j`.

1. *Subcritical population bound* (done, `N28.lintegral_popSum_le_sub`): for `q ≥ 0` with
   `κ(q) ≤ 0`, `E_x[F_q(𝐗(t))] ≤ x^q`. This holds for every such `q`, not only at roots. The
   single-cell inequality `E_x[X(t)^q + ∑_{b_j ≤ t} z_j^q] ≤ x^q` (`N28.lintegral_live_add_past_le`)
   follows from the restart of the cell at time `t`. The future daughter weight has mean
   `m(q) E_x[X(t)^q]` with `m(q) = 1 - κ(q)/Ψ(q) ∈ (0, 1]`. Induction on generations and Fatou's
   lemma conclude.
2. *Conditional bound* (done, `N28.lintegral_popSumE_le`): for a fixed Eve path `e`,
   `E[F_q(𝐗(t))] ≤ e(t)^q + ∑_{b_j ≤ t} z_j^q ≤ e(t)^q + ∑_{0 < s ≤ t} |Δ₋ e(s)|^q`. Distinct
   ranks are carried by distinct jumps (`N28.tsum_eveDaughter_le_jumpPowerSum`).
3. *Assembly* (done, `N28.ae_popSumE_lt_top`): the Eve path is moved into the càdlàg path space
   off a null set, where the discounted ranking is measurable (`N28.measurable_eveRank_dloc`).
   Independence gives a product law. Weighting by `(1 + e(t)^q + ∑ z_j^q)⁻¹` and applying
   Fubini gives `F_q(𝐗(t)) < ∞` almost surely wherever the Eve jumps are `q`-summable.
4. *Entrance jumps*: the finite-dimensional laws determine the law on càdlàg paths and
   `jumpPowerSum` is measurable there. It therefore suffices to bound the jumps of the equilibrium
   realization. Compensation for the strict pre-jump history gives the product of the expected
   duration and the negative-mark moment for a stopped cycle. The Lamperti jump formula bounds
   its contribution by the mark sum times the trigger mass raised to `q`. This mass is at most the
   terminal mass, whose `q`-power is geometrically discounted across the independent backwards
   cycles. At a splice the preceding segment contributes its terminal value and left limit.
   The central driver has locally finite mark sums by deterministic-time compensation.
   See `N28.entranceRealizationSummable_proof`.

**Corollary 4.4** (open). Steps, under `𝒬⁺_0`, with `Λ((0, ∞)) = 0`:
(a) First passage `T_x` of the Eve path at `x`: by spectral negativity `Z(T_x) = x`, and
`T_x → 0` as `x → 0`. Requires right-continuity at `0` and `Z(0) = 0` from the entrance law.
(b) Strong Markov property of the Eve path at `T_x`: the system restarted at `T_x`, with the
daughters born before `T_x` removed, has the law `ℙ⁺_x` of `𝐗` under `𝒫̂⁺_x`. Theorem 4.2
identifies the law under `𝒬⁺_x` with the law under `𝒫̂⁺_x`.
(c) `F_q` of the removed part is at most `∑_{s < T_x ∧ t} |Δ₋ Z(s)|^q → 0` (steps 1–4, including
`κ(q) = 0`).
(d) The time shift `t + T_x` vs `t` in `ℓ^q`: convergence of counts plus tail control, not
contractivity of ranking (false for `q < 1`, corrigendum), then the Lipschitz test.

**Corollary 4.5** (open).
*Lower bound:* `ℙ_1(ϵ > t) = ℙ_x(ϵ > 1)` for `x = t^{1/α}` (self-similarity);
`ℙ_x(ϵ > 1) = x^{ω₊} 𝓔̂⁺_x[1/M⁺(1)]` (Proposition 4.1 with `B = 1`, `f = y^{-ω₊}`) and
`𝓔̂⁺_x[1/M⁺(1)] ≥ 𝒫̂⁺_x(M⁺(1) ≤ K)/K`. So it suffices that `M⁺(1)` is tight under `𝒫̂⁺_x` as
`x → 0`, which follows from Corollary 4.4 and Lemma 4.3.
*Upper bound* (route D of the study): `u_q(t) = E_1 F_q(𝐗(t))` for `κ(q) < 0` satisfies
`u_q(t) - u_q(s) = κ(q) ∫_s^t E_1 F_{q-a}(𝐗(v)) dv` with `a = -α`. Hölder gives
`u_q = O(t^{-(ω₊-q)/a})`; then an extinction moment bound and branching at `t`.
Deterministic input: `{ϵ > t} = {∃ u, 𝒳_u alive at t}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- **Lemma 4.3**, given the `q`-summability of the jumps of the entrance path. -/
theorem lemma4_3_of_entranceJumpSummable (hJ : N28.EntranceJumpSummable) : Lemma4_3 := by
  intro c c' ωp α hc hα hlat hs Ω _ μ Z ξ ζ hE h hind t q hq hk
  exact N28.ae_popSumE_lt_top h hq.le hk hc.1 hE.2.1 hE.2.2.1 hind t
    (hJ c c' ωp α hc hα hlat hs Ω μ Z hE t q hq hk)

/-- **Lemma 4.3**, given one realization of the entrance law with `q`-summable jumps. -/
theorem lemma4_3_of_entranceRealization (hJ : N28.EntranceRealizationSummable) : Lemma4_3 :=
  lemma4_3_of_entranceJumpSummable (N28.entranceJumpSummable_of_realization hJ)

/-- **Lemma 4.3** (`L8`). -/
theorem lemma4_3_proof : Lemma4_3 :=
  lemma4_3_of_entranceRealization N28.entranceRealizationSummable_proof

end GrowthFragmentationMartingales
