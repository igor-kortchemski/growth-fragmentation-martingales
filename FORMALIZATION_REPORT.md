# Formalization report

Lean 4 formalization of *Martingales in self-similar growth-fragmentations and their connections
with random planar maps* by Jean Bertoin, Timothy Budd, Nicolas Curien and Igor Kortchemski. Names
are in the namespace `GrowthFragmentationMartingales`. Notation is that of the paper.

## Scope and versions

- **Paper formalized:** arXiv:1605.00581v2. The published version, Probab. Theory Related Fields
  172 (2018), no. 3, 663–724, doi:10.1007/s00440-017-0818-5, has the same numbering.
- **In scope:** the 24 numbered results: Lemma 2.1, Proposition 2.2, Lemma 2.3; Lemma 3.2, Theorem
  3.3, Lemma 3.4, Corollary 3.5, Lemma 3.6, Theorem 3.7; Proposition 4.1, Theorem 4.2, Lemma 4.3,
  Corollaries 4.4 and 4.5, Proposition 4.6, Theorem 4.7; Theorem 5.1, Proposition 5.2;
  Propositions 6.1, 6.3, 6.4 and 6.6, Corollary 6.7, Theorem 6.8. They are proved without assuming
  any result cited by the paper: what the paper takes from other works is proved here, in this
  repository or in its public dependencies, or is avoided by another argument.
- **Added statements:** 14 companion statements. They show that the hypotheses of the numbered
  results can be met, so that no statement holds vacuously for lack of objects: drivers of cell systems,
  shifted characteristics, tilted laws, marked spines, the entrance law from 0, the intrinsic area
  measure, stable processes and positive stable laws, the cumulant $\kappa_\theta$, the weight
  sequences, infinite Boltzmann maps and exhaustive peeling algorithms exist.
- **Not formalized:** the remarks.
- **Lean:** toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, and the public dependencies
  pinned in `lakefile.toml` and listed under [Proofs](#proofs-and-their-relation-to-the-paper).

## Result correspondence

Each statement is a proposition `Name : Prop` in a module `GrowthFragmentationMartingales.Statements.*`
(`Sections23`, `Section4`, `Section5` or `Section6`), and the theorem `name : Name`, with a
lowercase initial, is in `GrowthFragmentationMartingales/Results.lean`. All 38 are proved. Two
further theorems, the [conditional forms](#conditional-forms) of Theorems 4.2 and 4.7, are in
`GrowthFragmentationMartingales/Conditional.lean`.
"Entries" lists the Palomar entries, Martingales or Maps, whose Challenge,
`GrowthFragmentationMartingalesChallenge/Martingales.lean` or
`GrowthFragmentationMartingalesChallenge/Maps.lean`, states the result; C1–C10 refer to the [corrections](#corrections-to-the-paper).

| Paper | Lean | Module | Entries | Statement |
| --- | --- | --- | --- | --- |
| Lemma 2.1 | `lemma2_1` | `Sections23` | — | $\Phi^+=\kappa(\omega_++\cdot)$ is the exponent of characteristics with no killing, Gaussian coefficient $\sigma^2$ and Lévy measure $e^{\omega_+y}(\Lambda+\tilde\Lambda)(dy)$; $(\Phi^+)'(0)=\kappa'(\omega_+)>0$ and $\eta^+$ drifts to $+\infty$ |
| Proposition 2.2 | `proposition2_2` | `Sections23` | — | for every root $\omega\ge0$ of $\kappa$, $X(t)^\omega+\sum_{0<s\le t,\,s<\zeta}\lvert\Delta_-X(s)\rvert^\omega$ is a uniformly integrable martingale with the printed terminal value |
| Lemma 2.3 | `lemma2_3` | `Sections23` | — | $\mathcal M^-(1)\in L^{\omega_+/\omega_-}$; for a non-geometric cell, $\mathcal P_x(\mathcal M^-(\infty)>t)\sim Ct^{-\omega_+/\omega_-}$, and $\mathcal M^-(\infty)\in L^r$ iff $r<\omega_+/\omega_-$ (C1) |
| Lemma 3.2 | `lemma3_2` | `Sections23` | — | branching property of the enriched growth-fragmentation $\bar{\mathbf X}$ at a fixed time |
| Theorem 3.3 | `theorem3_3` | `Sections23` | Martingales | many-to-one: $\mathbb E_x\sum_i f(X_i(t))=\mathbb E^+_x[(x/Y^+(t))^{\omega_+}f(Y^+(t));\,Y^+(t)\text{ alive}]$ |
| Lemma 3.4 | `lemma3_4` | `Sections23` | — | (i) $\int_0^\infty E_x(X(t)^{q+\alpha})\,dt=-x^q/\Psi(q)$ if $\Psi(q)<0$, $\infty$ otherwise; (ii) characterization of the transition kernel (C2) |
| Corollary 3.5 | `corollary3_5` | `Sections23` | Martingales | $M^\pm$ are martingales or supermartingales according to the sign of $\alpha$; tail equivalents of $\mathbb E_xM^\pm(t)$ (C1, C3) |
| Lemma 3.6 | `lemma3_6` | `Sections23` | — | $M^+(t)=\lim_n\mathcal E_x(\mathcal M^+(n)\mid\bar{\mathcal F}_t)$ a.s., and in $L^1$ if $\alpha\le0$ |
| Theorem 3.7 | `theorem3_7` | `Sections23` | Martingales | $\mathcal E_x(\mathcal M^-(\infty)\mid\bar{\mathcal F}_t)=\mathcal A(\{b_\ell\le t\})+M^-(t)$; for $\alpha\ge0$, $\mathcal A(\{b_\ell<\infty\})=0$, $M^-$ bounded in $L^p$ for $p<\omega_+/\omega_-$, $M^-(\infty)=\mathcal M^-(\infty)$ (C1) |
| Proposition 4.1 | `proposition4_1` | `Section4` | — | $x^{\omega_+}\widehat{\mathcal E}^+_x[f(\hat{\mathcal X}(t))B]=\mathcal E_x[\sum_iX_i(t)^{\omega_+}f(X_i(t))B]$ for $\bar{\mathcal F}_t$-measurable $B\ge0$ |
| Theorem 4.2 | `theorem4_2` | `Section4` | Martingales | spinal decomposition under $\widehat{\mathcal P}^+_1$: law of the tagged cell and its generation; side families independent with laws $\mathbb P_x$ (C4) |
| Lemma 4.3 | `lemma4_3` | `Section4` | — | for $\alpha<0$ and $\kappa(q)\le0$, $F_q(\mathbf X(t))<\infty$ a.s. under $\mathcal Q^+_0$ (C5) |
| Corollary 4.4 | `corollary4_4` | `Section4` | — | for $\alpha<0$ and $\Lambda((0,\infty))=0$, $\mathbb P^+_x\to\mathbb P^+_0$ as $x\to0$ in finite-dimensional laws in $\ell^q$, $\kappa(q)\le0$ |
| Corollary 4.5 | `corollary4_5` | `Section4` | — | for $\alpha<0$ and $\Lambda((0,\infty))=0$, $\mathbb P_1(\epsilon>t)\asymp t^{\omega_+/\alpha}$ |
| Proposition 4.6 | `proposition4_6` | `Section4` | — | $\mathcal E_x[\sum_iX_i(t)^{\omega_-}f(X_i(t))B]=x^{\omega_-}\widehat{\mathcal E}^-_x[f(\hat{\mathcal X}(t))B]$ (C1) |
| Theorem 4.7 | `theorem4_7` | `Section4` | Martingales | spinal decomposition under $\widehat{\mathcal P}^-_1$ (C1, C4) |
| Theorem 5.1 | `theorem5_1` | `Section5` | Martingales | characterization of the exponents $\kappa_L(w+\cdot)$ of cumulants in locally largest form (C6) |
| Proposition 5.2 | `proposition5_2` | `Section5` | Martingales | hypergeometric $\Phi^+$: classification, killing rate, stable identification, the family $\kappa_\theta$ (C7) |
| Proposition 6.1 | `proposition6_1` | `Section6` | — | $W^{(\ell)}_n\sim c_0\,h^\uparrow(\ell)\,\gamma^{-\ell}\,n^{-4(\theta+1)/(2\theta+1)}$ (C9) |
| Proposition 6.3 | `proposition6_3` | `Section6` | — | law of the peeling exploration under $\mathbb P^{(\ell)}$, $\mathbb P^{(\ell)}_\bullet$, $\mathbb P^{(\ell)}_\infty$, and laws of the fillings of the holes (C9) |
| Proposition 6.4 | `proposition6_4` | `Section6` | — | the cycle and area martingales (C8, C9) |
| Proposition 6.6 | `proposition6_6` | `Section6` | Maps | scaling limits of the perimeters of the distinguished cycles under the three laws (C9) |
| Corollary 6.7 | `corollary6_7` | `Section6` | Martingales | $\mathcal M^-_\theta(\infty)$ has the law of $\mathfrak S(1/(\theta+1/2))$, $\theta\in(1/2,3/2]$ |
| Theorem 6.8 | `theorem6_8` | `Section6` | Maps | slicing at heights, $1<\theta<3/2$ (C9, C10) |

Companion statements, proved:

| Lean | Module | Entries | Statement |
| --- | --- | --- | --- |
| `existsCellDriving` | `Sections23` | Martingales, Maps | for all characteristics, independent drivers indexed by the Ulam tree exist (drivers only, see the note below) |
| `existsShift` | `Sections23` | Martingales, Maps | if $\kappa(\omega)=0$, $\omega>0$ and $\kappa<\infty$ on $[\omega,\omega+r]$, characteristics with exponent $\kappa(\omega+\cdot)$ exist |
| `existsAreaMeasure` | `Sections23` | Martingales, Maps | under Cramér's hypothesis, a measurable intrinsic area measure exists on every cell system |
| `existsTiltedLaw` | `Section4` | Martingales, Maps | on a suitable realization of the cell system, $\widehat{\mathcal P}^+_x$ exists for all $x>0$ at once |
| `existsMarkedDriver` | `Section4` | Martingales | the marked spine drivers at $\omega_+$ and at $\omega_-$ exist |
| `existsAreaTiltedLaw` | `Section4` | Martingales, Maps | $\widehat{\mathcal P}^-_x$ exists for every measurable intrinsic area measure |
| `existsEntranceLaw` | `Section4` | — | for $\alpha<0$ and non-lattice $\eta^+$, the entrance law $Q^+_0$ from 0 exists (C5) |
| `existsStableProcess` | `Section5` | Martingales | strictly $\theta$-stable processes with positivity parameter $\rho$ and any time constant exist, for $0<\theta<2$, $0<\rho<1$, $\theta\rho\le1$, $\theta(1-\rho)\le1$ |
| `weightClassNondegenerate` | `Section6` | Maps | the partition functions are finite and positive, and $\mathbb P^{(\ell)}$, $\mathbb P^{(\ell)}_\bullet$ are probability measures |
| `explicitWeightInClass` | `Section6` | Maps | the explicit weight sequence given in Section 6 belongs to the class, $1/2<\theta<3/2$ |
| `existsInfiniteBoltzmann` | `Section6` | Maps | the infinite Boltzmann map $\mathbb P^{(\ell)}_\infty$ exists |
| `existsExhaustiveAlgorithm` | `Section6` | Maps | a peeling algorithm that never stops while a hole remains exists |
| `existsPositiveStable` | `Section6` | Martingales | the positive stable law with Laplace transform $\exp(-(\Gamma(1+1/\beta)s)^\beta)$ exists, $0<\beta<1$ |
| `existsKappaThetaCell` | `Section6` | Martingales, Maps | for $1/2<\theta\le3/2$, unkilled characteristics in locally largest form with cumulant $\kappa_\theta$ exist |

**Note on `existsCellDriving`.** It gives the drivers only. The daughters of a cell are indexed by its
negative jumps, ranked by decreasing size, then by decreasing time (`IsRankedNegJump`); for some
characteristics a negative jump has infinitely many larger ones, hence no rank and no daughter, so the
theorem does not claim that a daughter is born at every negative jump. If $\kappa(\omega)\le0$ for some
$\omega>0$, the $\omega$-th powers of the absolute sizes of the negative jumps of a cell have a finite
sum almost surely, and every negative jump has a rank. This is so in the results that assume a positive
root of $\kappa$ and, with $\omega=\theta+1/2$, in those on $\kappa_\theta$. This remark explains the
statement; it is not a compared theorem.

### Conditional forms

| Paper | Lean | Module | Entries | Statement |
| --- | --- | --- | --- | --- |
| Theorem 4.2(ii) | `theorem4_2_conditional` | `Conditional` | Martingales | under $\widehat{\mathcal P}^+_1$, the sizes of the jumps of the tagged cell are measurable functions of the tagged path (the tagged cell and its generation), and conditionally on this path the side families are independent with laws $\mathbb P_x$, $x$ the size of the jump (C4) |
| Theorem 4.7(ii) | `theorem4_7_conditional` | `Conditional` | Martingales | the same under $\widehat{\mathcal P}^-_1$ (C1, C4) |

`theorem4_2` and `theorem4_7` state (ii) as an identity between means in which the sizes of the
jumps appear, without asserting that these sizes are functions of the tagged path. A review made
after the first public release noted this, and the two theorems above, added on 22 December 2026,
prove it, in the form of the conditional independence printed in the paper. As in `theorem4_2`, the
means are Lean's lower integrals, and the measurability of the side families is not asserted as a
separate clause.

## Corrections to the paper

Where a printed statement is false or does not apply as printed, the Lean statement uses a
corrected form. Ten statements, or groups of statements sharing one hypothesis, are corrected. For
each, the evidence is stated: some failures are immediate, others rest on examples recorded by the
reviews of the formalization (A1 and A2 below), which are not themselves proved in Lean. In every
case the corrected statement is proved in Lean.

1. **(C1) Cramér's hypothesis.** Printed: there is $\omega_-<\omega_+$ with $\kappa(\omega_-)=0$
   and $\kappa'(\omega_-)>-\infty$. Lean (`IsLowerRoot`): moreover $\omega_->0$. Why: with
   $\omega_-=0$ the exponent $\omega_+/\omega_-$ of Lemma 2.3 and Theorem 3.7 has no meaning, and the
   reviews recorded an example with $\omega_-=0$, a critical Galton–Watson genealogy, where the
   intrinsic martingale is not uniformly integrable. Affects Lemma 2.3, Corollary 3.5(ii), Theorem
   3.7, Proposition 4.6, Theorem 4.7 and the companions at $\omega_-$. In Section 6,
   $\omega_-=\theta+1/2>0$, so nothing changes there. Proposition 2.2 keeps every root
   $\omega\ge0$, as printed.
2. **(C2) Lemma 3.4(ii).** Printed: no condition on $\Psi$. Lean: part (ii) assumes $\Psi(q)<0$ for
   some $q>0$. Why: otherwise the hypothesis on $\varrho$ is empty, so every self-similar kernel
   satisfies it, for instance $\varrho_t(x,\cdot)=\delta_x$, and the conclusion fails unless $X$ is
   constant. The printed proof uses that $\{q>0:\Psi(q)<0\}$ has nonempty interior.
3. **(C3) Corollary 3.5(ii), tail equivalents.** Printed: $\mathbb E_x(M^-(t))\sim c\,x^{\omega_+}
   t^{(\omega_+-\omega_-)/\alpha}$ for $\alpha<0$ and $\mathbb E_x(M^+(t))\sim c'x^{\omega_-}
   t^{-(\omega_+-\omega_-)/\alpha}$ for $\alpha>0$, with no further condition. Lean: the first
   equivalent assumes $\eta^-$ non-lattice, the second $\eta^+$ non-lattice, where $\eta^\pm$ is
   any Lévy process with exponent $\kappa(\omega_\pm+\cdot)$, and the constants are chosen before
   $x$. The martingale and supermartingale assertions keep the printed hypotheses. Why: the proof
   rests on a tail estimate of Rivero that needs a non-lattice process. The reviews recorded a
   lattice example, with jumps $\pm\log2$, $\kappa(q)=2^q+8\cdot2^{-q}-6$, $\omega_-=1$ and
   $\omega_+=2$, in which the ratio has no limit.
4. **(C4) Theorems 4.2 and 4.7, side families.** Printed: at a jump where the tagged cell passes
   from $u$ to $ui$, $\hat{\mathbf X}_{n,j}$ collects the cells $uv$ with $v\ne i$. This keeps the
   descendants of $ui$ and the daughters of $u$ born before $b_{ui}$, which already belong to the
   tagged line or to earlier side families, so the asserted conditional independence cannot hold.
   Lean: the side family at such a jump is the continuation of $u$ after the jump, with the
   subtrees of the daughters of $u$ born after $b_{ui}$; at a jump without change of generation it
   is the daughter born and her descendants, as printed. Within a generation, the labels rank the
   negative jumps of the tagged cell, those at which a daughter is born (neither the positive jumps
   nor the killing), by decreasing absolute size, then by decreasing time; at a change of
   generation the absolute size of the jump is the size that the mother keeps.
5. **(C5) Lemma 4.3, entrance law from 0.** Printed: for $\alpha<0$ the laws $Q^+_x$ of $Y^+$
   converge weakly as $x\to0$, by the Feller property, to a law $Q^+_0$. Lean: $Q^+_0$ is the law
   of any càdlàg process whose finite-dimensional laws are the limits of those of $Y^+$ started
   from $x$, as $x\to0^+$ (`IsEntranceLaw`); Lemma 4.3 and `existsEntranceLaw` assume $\alpha<0$
   and $\eta^+$ non-lattice, and `existsEntranceLaw` proves that such a process exists. Why: the reviews
   found that for a lattice $\eta^+$ the laws $Q^+_x$ have no weak limit. Corollaries 4.4 and 4.5
   keep their printed hypotheses: without positive jumps, the spine is not lattice.
6. **(C6) Theorem 5.1.** The printed statement equates (i) uniqueness of a quintuple with
   $\Lambda_L$ on $(-\ln2,\infty)$ and (ii) uniqueness of $w$ in the symmetry condition, followed
   by finiteness of $f$ on $[1,w+1]$, analytic continuation to $[1,\infty)$ and the inequality
   $15f(4)\ge6f(5)+10f(3)$. In Lean, for each $w\ge0$, a
   representation $\Phi(q)=\kappa_L(w+q)$, $q\ge0$, with $\Lambda_L$ carried by $[-\log2,\infty)$,
   exists if and only if the symmetry test holds and $f$, on $(w,w+r)$ for any $r>0$ with
   $\int_{y>1}e^{ry}\Lambda(dy)<\infty$, extends to a real-analytic $F$ on $(\min(w,2),\infty)$ with
   $15F(4)-6F(5)-10F(3)\ge0$. It is then unique, with Gaussian coefficient $s^2$, Lévy measure
   $e^{-wy}\Lambda(dy)$ on $(-\log2,\infty)$ and **half** the mass of $e^{-wy}\Lambda(dy)$ at
   $-\log2$, and killing rate $15F(4)-6F(5)-10F(3)$. A unique pair (representation, shift) exists
   if and only if exactly one shift satisfies all three conditions.

   Two examples explain the changes to the support and finiteness conditions. For equal
   splits, take $S=\{1/3,2/3,1/2\}$ and $\Phi(q)=\sum_{x\in S}x(x^q-1)$. The image measure
   $\nu=\sum_{x\in S}x\delta_x$ gives symmetry only at $w=1$. Then
   $f(q)=\sum_{x\in S}x^q-3/2$ satisfies the inequality with equality, but the atom at
   $1/2$ rules out a representation on the open interval $(-\ln2,\infty)$.

   For finiteness, take $\Lambda_L$ with density $(1-x)^{-1-\delta}$ on $1/2<x<1$ in
   the variable $x=e^y$, with $1<\delta<2$. Choose the drift so that $\kappa_L(3)=0$
   and set $\Phi(q)=\kappa_L(3+q)$. Symmetry forces $w=3$, but $f(1)=\infty$ because
   the daughter term contains $\int_{1/2}^1(1-x)^{-\delta}\,dx$.

   Symmetry alone need not determine the shift. For $\Phi(q)=-q$ with $\Lambda=0$, every
   $w\ge0$ passes the symmetry test. The continuation is $F(q)=w-q$, so
   $15F(4)-6F(5)-10F(3)=-w$. Thus $w=0$ is both the only nonnegative shift passing all
   three conditions and the only one admitting a representation.
   The cut-off convention (F1) replaces the hypothesis $\int_{y>1}e^y\Lambda(dy)<\infty$.
7. **(C7) Proposition 5.2.** Printed: for $\Phi^+$ of the printed hypergeometric form, "the
   assertions of Theorem 5.1 are satisfied" iff $\hat\beta=1$ and $\hat\gamma\in(0,1/2]$, with the
   stable identification and the cumulant $\kappa_\theta$. Why: $\Phi^+$ has a pole at $\gamma<1$,
   so $\int_{y>1}e^y\Lambda(dy)=\infty$ and the printed Theorem 5.1 does not apply. Lean, under the
   cut-off convention, for unkilled characteristics whose exponent equals the hypergeometric
   formula on its moment domain $(0,\gamma)$: (i) some shift $w\ge0$ has a locally largest representation iff
   $\hat\beta=1$ and $\hat\gamma\le1/2$; (ii) then $w=1+\theta+\hat\gamma$, the killing rate is
   $2\cos(\pi\hat\gamma)\Gamma(2\theta)/\Gamma(\theta)$, it vanishes iff $\hat\gamma=1/2$, and then
   $\kappa=\kappa_\theta$ on $(\theta,2\theta+1)$; (iii) the Lamperti process of $\Phi^+$ is the
   $h$-transform, $h(y)=y^{\hat\gamma}$, of the $\theta$-stable process with positivity parameter
   $\rho=\gamma/\theta$, that is, that process conditioned to stay positive; (iv) for every
   $1/2<\theta\le3/2$, unkilled characteristics in locally largest form with cumulant $\kappa_\theta$
   exist, with roots $\theta+1/2<\theta+3/2$, and their two spines are one stable process with
   $\theta(1-\rho)=1/2$ conditioned to stay positive and to die continuously at 0. Part (iv)
   includes $\theta=3/2$, which would need $\gamma=1$, outside the printed range; the paper uses
   this family in Section 6.
8. **(C8) Proposition 6.4.** Printed, for every peeling algorithm: the cycle martingale is not
   uniformly integrable and converges to 0 almost surely. Lean: the two martingales, their
   positivity and the closedness of the area martingale hold for every algorithm; these two
   conclusions assume that the algorithm never stops while a hole remains (`IsExhaustive`). Why:
   for the algorithm that stops at once, the cycle martingale is the positive constant
   $f^\uparrow(\ell)$.
9. **(C9) Weight sequences of Section 6.** Printed: $\mathbf q$ admissible, critical and
   non-generic with $q_k\sim c\gamma^{k-1}k^{-1-\theta}$, $\theta\in(1/2,3/2)$. Lean
   (`IsWeightClass`): $\mathbf q\ne0$, $c,\gamma>0$, $1/2<\theta<3/2$, the same tail, and
   $Z=1/(4\gamma)>1$ with $f_{\mathbf q}(Z)=1-1/Z$ and $Z^2f'_{\mathbf q}(Z)=1$, where
   $f_{\mathbf q}(z)=\sum_{k\ge1}\binom{2k-1}{k}q_kz^{k-1}$. Why: the printed conditions do not tie
   $\gamma$ to the radius of $f_{\mathbf q}$; the reviews recorded a generic critical sequence that
   meets them, with $Z_{\mathbf q}=3$ and $\gamma=1/24$, for which the exponent of Proposition 6.1
   fails. Affects Propositions 6.1, 6.3, 6.4 and 6.6, Theorem 6.8 and the companions of Section 6;
   `explicitWeightInClass` shows that the paper's explicit example belongs to the class.
10. **(C10) Theorem 6.8, speed.** Printed: the limits are $\mathbf X^{(1-\theta)}_\theta(\mathsf
    c_{\mathbf q}t/\mathsf a_{\mathbf q})$. Lean: $\mathbf X^{(1-\theta)}_\theta(2\mathsf
    c_{\mathbf q}t/\mathsf a_{\mathbf q})$, with $\mathrm{Ball}^\dagger_r$ as defined in F6. The
    limit process is not constant, so the two time scales give different limits, and the printed
    speed does not hold for this definition of the ball. The factor 2 matches the count of
    edges: a peeling step consumes $\mathsf a_{\mathbf q}$ boundary edges on average, and a cycle
    of half-perimeter $p$ has $2p$ edges.

Lemma 2.3(i) is printed for $\mathcal M^-(1)$, while its proof works with $\mathcal M^-(0)$; Lean
states $\mathcal M^-(1)$, as printed.

## Form of the statements

These are conventions fixed by the formalization, not corrections.

- **(F1) Cut-off convention.** As the paper's footnotes in Section 2.1 and in Theorem 5.1 allow,
  $\Lambda$ needs only
  $\int_{y>1}e^{ry}\Lambda(dy)<\infty$ for some $r>0$, and
  $\Psi(q)=-\mathtt k+\frac12\sigma^2q^2+bq+\int(e^{qy}-1+q(1-e^y)\mathbf 1_{y\le1})\Lambda(dy)$, with
  values in $(-\infty,\infty]$. Under the paper's moment condition this is the printed formula
  with the drift $b-\int_{y>1}(1-e^y)\Lambda(dy)$. The drift of Lemma 2.1 is that of this convention.
- **(F2) Laws.** Each statement quantifies over every probability space carrying drivers with the
  prescribed laws (`IsDriver`, `IsCellDriving`), so it holds for every realization; the companion
  statements show that realizations exist. The tilted laws $\widehat{\mathcal P}^\pm_x$ are laws on
  pairs (cell system, leaf). Since $\mathcal M^+$ need not be uniformly integrable,
  `existsTiltedLaw` asserts $\widehat{\mathcal P}^+_x$ on a suitable realization only.
- **(F3) Formulations.** Martingale and conditional-expectation identities are stated with
  integrable real values and almost-sure equalities; the $L^1$ convergence to 0 in Corollary 3.5(i)
  is the convergence of the means, the processes being nonnegative. Corollary 4.4 tests the
  finite-dimensional laws with bounded measurable functions that are Lipschitz for the $\ell^q$
  distance, and $\asymp$ in Corollary 4.5 is a two-sided bound for large $t$. In Lemma 3.4(ii) a
  transition kernel is a measurable sub-Markovian semigroup on $(0,\infty)$ started at Dirac masses.
- **(F4) Section 5.** The last clause of Theorem 5.1 relates uniqueness of the pair to uniqueness
  of the shift under the corrected conditions. Stable processes are normalized up to a time
  constant. The $h$-transform of the killed stable process gives the process conditioned to stay
  positive or to die continuously at 0. $\kappa_\theta(q)=\frac{\cos(\pi(q-\theta))}{\pi}\Gamma(q-\theta)\Gamma(1+2\theta-q)$
  on $(\theta,2\theta+1)$, the printed formula after the reflection formula. The Eve cell of the
  growth-fragmentation with cumulant $\kappa_\theta$ is specified by its cumulant
  (`IsKappaThetaCell`); the paper's integral for $\Psi_\theta$ is read in compensated form, since
  the incomplete Beta integral it contains diverges.
- **(F5) Maps.** Bipartite maps are darts with an edge involution and a vertex rotation, up to
  rooted isomorphism, with boundary of perimeter $2\ell$, $\ell\ge1$. $\mathbb P^{(\ell)}_\infty$
  is any law that is the local limit of $\mathbb P^{(\ell)}$ conditioned on the number of
  vertices. In Proposition 6.3 the map with holes $\mathrm e$ is obtained by $n$ peeling steps in a
  finite map, the event $\mathfrak e_n=\mathrm e$ is an isomorphism of maps with holes, the
  conditional laws are written in joint form, and events on pointed maps are invariant under
  isomorphism. Proposition 6.6 assumes, as the paper does at the start of its Section 6.4, that the
  algorithm never stops while a hole remains; equal perimeters are resolved by taking the first new
  cycle; the search for the next cycle starts with the peeling step at time 0, which the printed
  recursion, with $\sigma_0=0$ and $\sigma_{i+1}=\inf\{j>\sigma_i:\dots\}$, literally skips; and $Y^\pm_\theta$ are the cell processes with exponents $\kappa_\theta(\omega_\pm+\cdot)$
  and index $-\theta$, started from 1.
- **(F6) Theorem 6.8.** The print omits the definition of $\mathrm{Ball}^\dagger_r$. Lean follows
  Curien's *Peeling random planar maps* (Saint-Flour lecture notes, 2023), Definition 13.8: at
  $m=\lfloor r\rfloor$, keep the faces at dual distance at most $m$ from the root face, cut every
  edge whose two incident faces are both at distance $m$, and keep every hole; at radius 0 it is
  the root face. The half-perimeters are ranked with multiplicity. Two conclusions are added: the
  series defining $\mathsf a_{\mathbf q}$ converges, and almost surely the limit takes values in
  $\ell^\downarrow_{\theta+3/2}$ at all times, under each of the three laws. $\mathbb P^+_1$ and
  $\mathbb P^-_1$ are the laws under $\widehat{\mathcal P}^+_1$, at $\omega_+=\theta+3/2$, and under
  $\widehat{\mathcal P}^-_1$, tilted by the intrinsic area at $\omega_-=\theta+1/2$.
- **(F7) Corollary 6.7** is stated as printed: for every characteristics whose cumulant equals
  $\kappa_\theta$ on $(\theta,2\theta+1)$ and every index $\alpha$. The equality in law is written
  in $[0,\infty]$, so it includes $\mathcal M^-_\theta(\infty)<\infty$ almost surely.

## Proofs and their relation to the paper

The proofs follow the paper, with the repairs that the corrections need, and prove the results it
cites or avoid them. The following points are substantive.

- **Section 2.** A compensation formula for the negative jumps of a cell gives the expected sum
  of the powers of the negative jumps, which the paper cites from Bertoin's Lemma 4, and with it
  Proposition 2.2. Lemma 2.3 is proved through a signed defect equation for the tail of the
  intrinsic martingale.
- **Section 3.** Theorem 3.3 is proved along a spine that may switch cells repeatedly. Lemma 3.4(ii)
  identifies the kernel through its resolvent and the uniqueness of Laplace transforms in time.
  Corollary 3.5 proves the perpetuity tail estimates it cites from Rivero, by an Esscher tilt and a
  signed renewal argument. In Theorem 3.7(i), the measurability of the area born before time $t$
  with respect to $\bar{\mathcal F}_t$ comes from the compensators of the birth weights of the
  generations.
- **Section 4.** The entrance law from 0 is constructed by renewal and overshoot estimates. The
  spinal decompositions factorize the tagged path at each change of generation, with the side
  families of C4.
- **Section 5.** Theorem 5.1 determines the characteristics from the exponent on an interval and
  uses analytic continuation from a germ. In Proposition 5.2, the facts on hypergeometric Lévy
  processes and on the β-family that the paper cites from Kuznetsov and Pardo and from Kuznetsov
  are proved here or avoided; the cases $\theta=1$ and $\theta=3/2$ are treated separately.
- **Section 6.** Proposition 6.1 uses a bijection between maps and trees, ported locally from the
  dependency `random-trees-lean` (`Proofs/P61/MobileBijectionBase.lean` and
  `MobileBijection.lean`); a later release is to use the dependency's own version once it exposes
  the facts needed here. Proposition 6.6 uses the invariance principle for self-similar
  Markov chains of Bertoin and Kortchemski, from the dependency `self-similar-markov-chains`, for
  all three limits and including $\theta=1$. Corollary 6.7 follows the paper's fixed-point argument;
  the convergence of the rescaled volume that the paper cites from Budd and Curien is proved here,
  and the endpoint $\theta=3/2$ uses the triangulations of `planar-maps-growth-fragmentations`. The
  fact that the law of $\mathcal M^-(\infty)$ depends only on $\kappa$ and $\alpha$, which the paper
  takes from a remark based on work of Shi, is proved by a coupling that reflects negative jumps,
  together with Theorem 3.7. Theorem 6.8 is deduced from Proposition 6.6: the convergence under
  $\mathbb P^{(\ell)}$ by an induction over cutoffs, under $\mathbb P^{(\ell)}_\infty$ by absolute
  continuity, and under $\mathbb P^{(\ell)}_\bullet$ by a volume-weighted version of the induction.

Dependencies, all public and pinned in `lakefile.toml`:
- `random-trees-lean` (package `bgw`, `v1.1.0`) gives Lévy processes, compound Poisson and stable
  processes, the key renewal theorem, the Skorokhod space and random walks.
- `planar-maps-growth-fragmentations`, the formalization of arXiv:1507.02265, gives the peeling of
  planar maps, convergence in law on the Skorokhod space, tools for cell systems, and the
  triangulations used at $\theta=3/2$.
- `self-similar-markov-chains` gives the invariance principle used for Proposition 6.6.
- `percolation-looptrees` gives facts on planar submaps used for Proposition 6.3.
- `random-stable-looptrees` is a dependency of these.

None of them is imported by the Challenges.

## Statement review

All dates are 2026.

- **Route and decisions, 20 December.** GPT-6.3 Astra studied the paper, its proof routes and the
  Palomar split, and reported suspected errors (A1). A Claude Opus audit checked each one (A2):
  it confirmed those behind C1, C3, C4, C5, C6, C7 (as a hypothesis mismatch), C8 and C9, and
  found the factor 2 of C10 likely, to be settled by a Lean proof. C2 arose later, from the blind
  review of Lemma 3.4. Astra then proposed decisions P1–P13 on the corrected readings, the
  conventions, the six Palomar entries and the order of work (A3). The
  coordinating agent proposed P14, to state Corollary 6.7 as printed, after Astra rejected a
  restricted form. Igor Kortchemski ratified P1–P14 on 20 December.
- **Audits and read-backs.** Claude Sonnet auditors checked the fidelity of each section's
  statements to the paper. Their findings led to fixes: sure, not almost sure, path regularity of
  the drivers; Lipschitz test functions only between $\ell^q$ points in Corollary 4.4; invariance
  under isomorphism in Proposition 6.3(ii). Agents that had not seen the paper read back Theorems
  3.3 and 3.7 and Corollary 3.5 from their elaborated Lean forms.
- **Blind reviews.** GPT-6.3 Astra and Gemini Carbon High reviewed each of the 38 statements (not
  the two conditional forms, added later) blind and separately against the paper. A statement was approved provisionally when both approved the
  same version. Rejections were fixed and reviewed again by both, in three rounds: Lemma 3.4 (an
  excess hypothesis removed, and the condition of C2 added), the measurability of the area
  measure, the order of quantifiers in Corollary 3.5, the tilted laws (on a suitable realization
  only), the ranking of labels in Theorems 4.2 and 4.7, a finite witness map in Proposition 6.3,
  and the general form of Corollary 6.7.
- **Freezes and order relative to proof work.** On 20 December, 33 provisionally approved
  statements were frozen (commit `ee2ba06`), and proof work began on them. The other five
  (Proposition 6.3, Corollary 6.7, `existsShift`, `existsStableProcess`, `existsKappaThetaCell`)
  were approved in the second and third rounds, and all 38 statements, with every definition and
  statement file, were frozen the same morning (commit `5bb4dd0`). One exception: the proof of
  `existsShift` was written while the second of its two reviews, in the third round, was pending;
  that review then approved it.
- **Ratification.** Igor Kortchemski ratified every statement-level provisional approval on 20
  December, after proof work had begun on the provisionally approved statements.
- **Challenges.** A Claude Sonnet auditor reviewed the docstrings of the six Challenges of the
  first interface (see [Verification](#verification)); the fixes changed comments only.
- **Second review, 22 December.** After the first public release, Claude Sonnet auditors compared the ten
  numbered results of the two entries, and their companions, with the paper once more. All
  passed. Their remarks led to the conditional forms of Theorems 4.2 and 4.7, reviewed in turn by
  a Claude Sonnet auditor, and to additions to C6 and F5.

The kernel checked every proof. No human line-by-line review of the proofs is claimed.

## Verification

The [Challenges](#result-correspondence) restate the compared results, and every definition they
use, importing only Mathlib. Their `sorry`s are deliberate, since a Challenge only states. The
entry Martingales compares 19 declarations, listed in `comparator/martingales.json`: eight numbered
results, the conditional forms of Theorems 4.2 and 4.7, and nine companion statements. The entry Maps compares 12, listed in `comparator/maps.json`:
two numbered results and ten companion statements.

The interface first had six entries, A to F, which also compared Corollaries 4.4 and 4.5,
Proposition 6.4 and `existsEntranceLaw`. On 22 December 2026, after a review by GPT-6.3 Astra, it
was merged into the present two, with the statements unchanged. The checks below that name entries
A to F were made on the six-entry interface.

- **Statements frozen:** on 21 December 2026, on the Lean sources of the first public commit, a check
  against the second freeze record confirmed that the frozen statements and definitions are
  unchanged, that each of the 38 theorems proves its frozen statement, and that each uses only
  `propext`, `Classical.choice` and `Quot.sound`.
- **Local Comparator, two entries:** `scripts/local_compare.py` with `comparator/martingales.json` and
  `comparator/maps.json`, on 22 December 2026: both passed (statements and reachable constants
  match, only permitted axioms, Solution replayed in `leanchecker` and NanoDa).
- **Conditional forms:** on 22 December 2026, after the checks of commit `940dcc7` listed below,
  `theorem4_2_conditional` and `theorem4_7_conditional` were added to the library and to the entry
  Martingales, whose other 17 statements are unchanged. The local Comparator run of this entry with its
  19 statements passed the same day. On commit `7fe69d5`, the same day,
  [CI](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/51066257457) passed, with the axioms of the 40 theorems, and so did
  the full Palomar [preflight](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/51066295633) of
  Martingales: status `pass`, stage `complete`, with the same single warning as below. Later commits
  change documentation, metadata and docstrings only. The CI and Palomar preflight results below are those of
  commit `940dcc7`, where Martingales had 17 statements.
- **CI, two entries:** the [CI workflow](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/51021180306) passed on commit `940dcc7` on
  22 December 2026.
- **Palomar preflight, two entries:** the full mechanical preflight of Palomar's official verifier passed
  for [Martingales](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/51021191551) and [Maps](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/51021197296) on commit `940dcc7` on
  22 December 2026: status `pass`, stage `complete`, no diagnostics. The one warning, for each, is that
  the Challenge exceeds the preferred 32 KiB / 300-line review size.
- **Local Comparator, six entries:** `scripts/local_compare.py`, run for each configuration, also replays the
  Solution in `leanchecker` and NanoDa. On 21 December 2026, on the
  Lean sources of the first public commit, entries A to E passed: statements and reachable
  constants match, only permitted axioms are used, and both kernel replays accept the Solution.
  The kernel replay of entry F then needed more than 40 GB of memory. The cause was one step of
  the proof in `Proofs/T68P/MapRestartTransport.lean`, which left the kernel to identify two
  measures by unfolding their definitions; on 22 December 2026 that step was rewritten as an
  explicit proof by cases (no statement changed), eleven unused modules were removed, and entry F
  passed all checks, its replay staying under 14 GB. The Challenge and Solution modules were also
  renamed, with unchanged contents, because a dependency defines modules of the same names.
- **CI and clean build, six entries:** the [CI workflow](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943033026) passed on commit `f1de55d` on
  22 December 2026: a build from a fresh clone on a GitHub runner, the six Challenges and
  Solutions, and the axioms of the 38 theorems (only `propext`, `Classical.choice`,
  `Quot.sound`).
- **Palomar preflight, six entries:** the full mechanical preflight of Palomar's official verifier (pipeline
  `3b141ab`, profile `palomar-standard-v1`) passed on commit `f1de55d` on 22 December 2026 for
  each entry: [A](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943053805), [B](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943065884), [C](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943077674), [D](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943089235), [E](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943100158), [F](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943113489). Its only warning, for each entry, is that the Challenge exceeds the
  preferred review size of 32 KiB and 300 lines (the limits are 1,000 lines and 100 KiB). This is
  the submitter's check, distinct from Palomar's own verification of a submitted commit.
