# Martingales in self-similar growth-fragmentations and their connections with random planar maps

[![CI](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main`: the library, the six Challenges and their
Solutions, and the axioms of the 38 theorems. On 22 December 2026, the full preflight of
[Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations, passed on commit
`f1de55d` for all six entries: [A](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943053805), [B](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943065884), [C](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943077674), [D](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943089235), [E](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943100158), [F](https://github.com/igor-kortchemski/growth-fragmentation-martingales/actions/runs/50943113489). Later commits change documentation only. Details are in the
[report](FORMALIZATION_REPORT.md#verification).

This is a Lean 4 and Mathlib formalization of *Martingales in self-similar growth-fragmentations
and their connections with random planar maps* by Jean Bertoin, Timothy Budd, Nicolas Curien and
Igor Kortchemski, *Probability Theory and Related Fields* 172 (2018), no. 3, 663–724,
[doi:10.1007/s00440-017-0818-5](https://doi.org/10.1007/s00440-017-0818-5)
([arXiv:1605.00581v2](https://arxiv.org/abs/1605.00581v2)). **All 24 numbered results of the paper
are stated in Lean and proved, together with 14 companion statements. Ten printed statements, or
groups of statements, are corrected ([below](#main-results)). No result cited by the paper is
assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry` outside the Challenges.**
Links: [statements](GrowthFragmentationMartingales/Statements) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

In a self-similar growth-fragmentation $\mathbf X$, each cell evolves as a positive self-similar
Markov process of index $\alpha$, obtained by Lamperti's transform from a Lévy process with Laplace
exponent $\Psi$. At each negative jump of a cell, a daughter cell is born with the size of the jump.
The cumulant function $\kappa(q)=\Psi(q)+\int_{(-\infty,0)}(1-e^y)^q\,\Lambda(dy)$ has a root
$\omega_+$ with $\kappa'(\omega_+)>0$, and, under Cramér's hypothesis, a second root
$\omega_-<\omega_+$. The paper builds martingales from these roots: the many-to-one formula
(Theorem 3.3) gives the martingales and supermartingales $M^\pm(t)=\sum_i X_i(t)^{\omega_\pm}$
(Corollary 3.5), and the intrinsic area $\mathcal M^-(\infty)$, terminal value of the genealogical
martingale at $\omega_-$, is related to $M^-$ (Theorem 3.7). Under the law tilted by the
genealogical martingale at $\omega_+$, and under the law that tags a leaf by the intrinsic area, a
tagged cell carries a spinal decomposition (Theorems 4.2 and 4.7). Section 5 characterizes the
cumulant functions of growth-fragmentations and finds a family $\kappa_\theta$ tied to stable
processes. Section 6 connects $\kappa_\theta$ with Boltzmann planar maps with large faces: the
perimeters of their peeling explorations converge to self-similar Markov processes (Proposition
6.6), the intrinsic area has an explicit stable law (Corollary 6.7), and slicing the maps at
heights gives the growth-fragmentation itself (Theorem 6.8).

Names are in the namespace `GrowthFragmentationMartingales`. The statements are in
[Statements](GrowthFragmentationMartingales/Statements) and the theorems in
[Results.lean](GrowthFragmentationMartingales/Results.lean). The table lists the 13 results compared
in the six Palomar entries.

| Entry | Paper | Lean | Statement |
| --- | --- | --- | --- |
| A | Theorem 3.3 | [`theorem3_3`](GrowthFragmentationMartingales/Statements/Sections23.lean) | many-to-one: $\mathbb E_x\sum_i f(X_i(t))=\mathbb E_x[(x/Y^+(t))^{\omega_+}f(Y^+(t));\,Y^+(t)\text{ alive}]$ |
| A | Corollary 3.5 | [`corollary3_5`](GrowthFragmentationMartingales/Statements/Sections23.lean) | $M^\pm$ are martingales or supermartingales according to the sign of $\alpha$; tail equivalents of $\mathbb E_x M^\pm(t)$ for non-lattice spines |
| A | Theorem 3.7 | [`theorem3_7`](GrowthFragmentationMartingales/Statements/Sections23.lean) | $\mathcal E_x(\mathcal M^-(\infty)\mid\bar{\mathcal F}_t)=\mathcal A(\{b_\ell\le t\})+M^-(t)$; for $\alpha\ge0$, $M^-$ is bounded in $L^p$, $p<\omega_+/\omega_-$, and $M^-(t)\to\mathcal M^-(\infty)$ a.s. |
| B | Theorems 4.2, 4.7 | [`theorem4_2`](GrowthFragmentationMartingales/Statements/Section4.lean), [`theorem4_7`](GrowthFragmentationMartingales/Statements/Section4.lean) | spinal decompositions under $\widehat{\mathcal P}^+_1$ and $\widehat{\mathcal P}^-_1$ |
| B | Corollary 4.4 | [`corollary4_4`](GrowthFragmentationMartingales/Statements/Section4.lean) | for $\alpha<0$ and no positive jumps, $\mathbb P^+_x\to\mathbb P^+_0$ as $x\to0$, finite-dimensional laws in $\ell^q$ |
| B | Corollary 4.5 | [`corollary4_5`](GrowthFragmentationMartingales/Statements/Section4.lean) | for $\alpha<0$ and no positive jumps, $\mathbb P_1(\epsilon>t)\asymp t^{\omega_+/\alpha}$ |
| C | Theorem 5.1 | [`theorem5_1`](GrowthFragmentationMartingales/Statements/Section5.lean) | $\Phi=\kappa_L(w+\cdot)$ for a cumulant $\kappa_L$ in locally largest form iff a symmetry test and an analytic test hold; then $\kappa_L$ is unique and explicit |
| C | Proposition 5.2 | [`proposition5_2`](GrowthFragmentationMartingales/Statements/Section5.lean) | hypergeometric $\Phi^+$: classification, killing rate $2\cos(\pi\hat\gamma)\Gamma(2\theta)/\Gamma(\theta)$, stable processes, the family $\kappa_\theta$ |
| D | Proposition 6.4 | [`proposition6_4`](GrowthFragmentationMartingales/Statements/Section6.lean) | the cycle and area martingales of a peeling exploration |
| D | Proposition 6.6 | [`proposition6_6`](GrowthFragmentationMartingales/Statements/Section6.lean) | $\ell^{-1}P(\lfloor\ell^\theta t\rfloor)$ converges to $Y^+_\theta$, $X^{(-\theta)}_\theta$, $Y^-_\theta$ at time $\mathsf c_{\mathbf q}t$ |
| E | Corollary 6.7 | [`corollary6_7`](GrowthFragmentationMartingales/Statements/Section6.lean) | $\mathcal M^-_\theta(\infty)$ has the law of $\mathfrak S(1/(\theta+1/2))$, for $\theta\in(1/2,3/2]$ |
| F | Theorem 6.8 | [`theorem6_8`](GrowthFragmentationMartingales/Statements/Section6.lean) | slicing at heights: $\ell^{-1}\mathbf L(\ell^{\theta-1}t)\to\mathbf X^{(1-\theta)}_\theta(2\mathsf c_{\mathbf q}t/\mathsf a_{\mathbf q})$, $1<\theta<3/2$, under three laws |

The other numbered results are Lemmas 2.1, 2.3, 3.2, 3.4, 3.6 and 4.3, and Propositions 2.2, 4.1,
4.6, 6.1 and 6.3. The 14 companion statements show that the hypotheses can be met, from cell
systems to infinite Boltzmann maps. The [report](FORMALIZATION_REPORT.md#result-correspondence)
lists all 38 theorems.

**Corrections.** Ten printed statements, or groups sharing a hypothesis, are corrected:
Cramér's hypothesis requires $\omega_->0$; Lemma 3.4(ii) assumes $\Psi(q)<0$ for some $q>0$; the
tail equivalents of Corollary 3.5(ii) and the entrance law of Lemma 4.3 assume non-lattice spines;
the side families of Theorems 4.2 and 4.7 at a change of generation are redefined; Theorem 5.1
gives half the mass at $-\log2$ to equal splits and asks for analytic continuation from a germ;
Proposition 5.2 is restated under the cut-off convention of the paper's footnote; the last two
conclusions of Proposition 6.4 assume an algorithm that never stops while a hole remains; the
weight sequences of Section 6 are tied to $\gamma$ by the criticality equations; the speed in
Theorem 6.8 is $2\mathsf c_{\mathbf q}/\mathsf a_{\mathbf q}$, not
$\mathsf c_{\mathbf q}/\mathsf a_{\mathbf q}$. Theorem 6.8 also defines $\mathrm{Ball}^\dagger_r$,
which the print leaves undefined. See [Corrections to the
paper](FORMALIZATION_REPORT.md#corrections-to-the-paper), which also lists the conventions fixed by
the formalization.

**Proof routes.** The results that the paper cites are proved here or avoided, among them the jump
formula of Bertoin's Lemma 4, Rivero's perpetuity tails, the hypergeometric and stable computations
of Proposition 5.2, and, for Corollary 6.7, the volume limit and the dependence of
$\mathcal M^-(\infty)$ on $\kappa$ alone. See the
[report](FORMALIZATION_REPORT.md#proofs-and-their-relation-to-the-paper).

**Compared statements.** Six Challenges, [GrowthFragmentationMartingalesChallenge/A.lean](GrowthFragmentationMartingalesChallenge/A.lean) to
[GrowthFragmentationMartingalesChallenge/F.lean](GrowthFragmentationMartingalesChallenge/F.lean), restate the compared results with Mathlib alone, including
every definition they use, with the companion statements that each one needs. A local run of the
check of Lean's Comparator has compared each Challenge with its Solution (entries A to E on
21 December 2026, entry F on 22 December 2026). For every entry, the statements and all the
constants they reach match, the Solution uses only the permitted axioms, and `leanchecker` and
NanoDa replay it.

Not formalized: the remarks of the paper.

## Where to start

- [GrowthFragmentationMartingalesChallenge/](GrowthFragmentationMartingalesChallenge): the six Challenges, with all their definitions, importing only Mathlib.
  Their `sorry`s are deliberate, since these files only state. [GrowthFragmentationMartingalesSolution/](GrowthFragmentationMartingalesSolution) exports the
  proved declarations, and [comparator/](comparator) lists the compared names of each entry.
- [Defs/](GrowthFragmentationMartingales/Defs): characteristics and cumulants, cell systems and
  populations, spines, planar maps and peeling.
- [Statements/](GrowthFragmentationMartingales/Statements): the 38 statements, in four files.
- [Results.lean](GrowthFragmentationMartingales/Results.lean): one theorem per statement, and
  [Proofs/](GrowthFragmentationMartingales/Proofs): the proofs.

## Verify

The project pins Lean `v4.35.0` and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`). It also pins four public repositories, listed in
[lakefile.toml](lakefile.toml):
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.0`,
[percolation-looptrees](https://github.com/igor-kortchemski/percolation-looptrees),
[self-similar-markov-chains](https://github.com/igor-kortchemski/self-similar-markov-chains) and
[planar-maps-growth-fragmentations](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations),
and through them [random-stable-looptrees](https://github.com/igor-kortchemski/random-stable-looptrees).
All pins are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/growth-fragmentation-martingales.git
cd growth-fragmentation-martingales
lake exe cache get
lake build
lake build GrowthFragmentationMartingalesChallenge GrowthFragmentationMartingalesSolution
```

Do not run `lake update`. In VS Code, open the cloned folder itself.

To compare a Challenge with its Solution, run
`python3 -I scripts/local_compare.py ../compare-out-A --config comparator/A.json` from the clone,
and likewise for `B` to `F`. Each output folder must lie outside the clone and be new or empty.
The script checks three things:
- the declarations of the configuration match, with every constant they reach;
- they use only the permitted axioms;
- the Solution replays in two kernel checkers shipped with Lean, `leanchecker` and NanoDa.

It runs without the sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of
the 38 theorems; it does not run the comparison.

## How it was made

The formalization was produced from 19 to 21 December 2026 with AI coding agents under the
direction of Igor Kortchemski, a coauthor of the paper. The agents ran in Claude Code (Claude Opus
and Sonnet, as coordinator, workers and auditors) and OpenAI Codex (GPT-6.2 Sol for proofs, GPT-6.3
Astra for proof routes and statement reviews), and Kimi (Moonshot AI) models wrote a few routine
proofs. Two reviewers of different families, GPT-6.3 Astra and Gemini Carbon High (Google), read
each key statement blind and separately against the paper. Both approved every final version, all
but one companion statement before proof work on it began. Igor Kortchemski ratified these
approvals and the decisions on corrected readings the same day. The kernel checked every proof. No
human line-by-line review of the proofs is claimed. The
[report](FORMALIZATION_REPORT.md#statement-review) gives the review history.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/growth-fragmentation-martingales/issues) or
a pull request, keeping the pinned versions and the statements unchanged.
