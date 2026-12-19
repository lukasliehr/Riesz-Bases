# Characterization of convex sets admitting a Riesz basis of exponentials

This repository contains the Lean 4 formalization of the following theorem:

<table><tr><td>

**Theorem.** Let $d \geq 1$ and let $K \subseteq \mathbb R^d$ be a convex set
of positive Lebesgue measure. Then $K$ admits a Riesz basis of exponentials
if and only if its closure is a centrally symmetric polytope whose facets
are centrally symmetric.

</td></tr></table>

Recall that for a countable set of frequencies $\Lambda \subseteq \mathbb R^d$, write
$e_\xi(x) = e^{2\pi i \langle \xi,x\rangle}$. These exponentials are said to form a
Riesz basis of $L^2(K)$ if their complex linear span is dense in $L^2(K)$ and there
are constants $0 < \alpha \leq \beta < \infty$ such that

$$
\alpha \sum_{\xi\in S} |c_\xi|^2
 \leq 
\left\|\sum_{\xi\in S} c_\xi e_\xi\right\|_{L^2(K)}^2
 \leq 
\beta \sum_{\xi\in S} |c_\xi|^2
$$

for every finite $S \subseteq \Lambda$ and every choice of complex coefficients $c_\xi$.
The Lean definitions `IsCompleteSystem` and `HasRieszBounds` in [Showcase.lean](Showcase.lean) express these
two conditions.

The geometric conditions concern $\overline K$. A facet is a face of
dimension $d-1$. There is no symmetry requirement on faces of lower dimension.

## Guide

Start with [Showcase.lean](Showcase.lean). It gives all the definitions needed
to read `MainResult` and imports only Mathlib. [Showcase_WithProofs.lean](Showcase_WithProofs.lean)
gives the identical statement with the complete proof.

- [MainTheorem.lean](RieszBases/MainTheorem.lean) combines [necessity](RieszBases/Necessity/StatementB.lean),
  [sufficiency](RieszBases/Sufficiency/StatementA.lean) and the [low-dimensional cases](RieszBases/Reductions.lean).
- The [axiom audit](RieszBases/Checks/Axioms.lean) checks `MainResult` and the main ingredients of its proof. The public theorem depends on exactly `propext`, `Classical.choice` and `Quot.sound`.

## Build and verification

The project pins Lean `v4.35.0` and the Mathlib revision in [lake-manifest.json](lake-manifest.json).
With [Lean](https://lean-lang.org/install/) installed, run the following from the repository root.

```bash
lake exe cache get
lake build
```

To run the axiom audit separately after the build, use
`lake env lean RieszBases/Checks/Axioms.lean`.
On Linux with Bubblewrap installed, `lake comparator` uses
[comparator.json](comparator.json) to compare the two showcases and
check the proof of `MainResult`.
