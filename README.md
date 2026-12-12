# The logarithmically averaged Chowla conjecture

[![Lean and paper](https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture/actions/workflows/verify.yml/badge.svg?branch=main&event=push)](https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture/actions/workflows/verify.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-28546e)](lean-toolchain)
[![Paper, 24 pages](https://img.shields.io/badge/PDF-24_pages-11665f)](paper/chowla-all-orders.pdf)

**[Read the paper](paper/chowla-all-orders.pdf)** · [Download PDF](https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture/raw/refs/heads/main/paper/chowla-all-orders.pdf) · [LaTeX source](paper/chowla-all-orders.tex) · [Lean companion](lean/README.md) · [Download everything](https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture/archive/refs/heads/main.zip)

This manuscript proposes a proof of logarithmically averaged Chowla at every fixed order, **assuming Dirichlet GRH**. The argument is open for review. The automated checks cover two intermediate results in Lean and the paper build. The proof of the main theorem is written in the paper.

## What would four consecutive signs look like?

Write **+** if an integer has an even number of prime factors and **−** if it has an odd number, counting repetitions. These are the values of the Liouville function $\lambda$. For example, $12=2^2\cdot 3$ gives **−**, while $14=2\cdot 7$ gives **+**.

Read each column from top to bottom. If we sample the starting integer $n\le X$ with weight $1/n$, the conjecture predicts that **each column has limiting probability $1/16$**.

![All sixteen possible columns of four consecutive Liouville signs, from four plus signs to four minus signs](docs/signs.svg)

The same prediction gives probability $2^{-k}$ for any prescribed pattern on $k$ distinct sites, however far apart they are.

## Theorem 1.2

For fixed distinct integer shifts $h_1,\ldots,h_k$ and any fixed $c>0$, the proposed result under Dirichlet GRH is

```math
\frac{1}{\log\omega}\sum_{X/\omega \lt n \le X}
\frac{\lambda(n+h_1)\cdots\lambda(n+h_k)}{n}
\longrightarrow 0
\qquad ((\log X)^c \le \omega \le X).
```

Taking $\omega=X$ gives the usual logarithmic mean up to $X$. The argument leaves open the general case of arbitrarily slowly growing $\omega$ and the unweighted Chowla conjecture.

## A route through the paper

| Pages | What to look for |
| --- | --- |
| 1–4 | The conjecture and the passage from prime-spaced shifts to fixed shifts |
| 4–9 | How sampling on prime grids affects local Gowers norms |
| 9–14 | Lifting a test to longer intervals and recovering an identity at its original length |
| 15 | Binary word frequencies, logarithmic Sarnak and affine forms |
| 15–24 | The prime grid lemma, the six inputs to the Lean implication and references |

The central step is Proposition 1.3. It transfers an estimate on intervals longer than every fixed power of $\log X$ to intervals of length $(\log X)^\eta$ for **each fixed** $\eta>0$.

## What the green check means

| Check | Scope |
| --- | --- |
| [Backward.lean](lean/Backward.lean) | Proves the scalar binomial lemma used in Section 6. [Axiom report](lean/Backward.log) |
| [ShortOrderCore.lean](lean/ShortOrderCore.lean) | Deduces the short-interval estimate (1.3) from six explicit hypotheses. [Theorem type and axiom report](lean/ShortOrderCore.log) |
| [Paper build](scripts/build-paper.sh) | Compiles the LaTeX source and checks the references and PDF files. |

The hypotheses in Appendix B and the deduction of Theorem 1.2 still require mathematical review. **[See the six inputs and reproduce the checks](lean/README.md)**.

## Background and discussion

- [Tao on two-point correlations](https://arxiv.org/abs/1509.05422)
- [Tao and Teräväinen on odd orders](https://arxiv.org/abs/1708.02610)
- [Matomäki, Radziwiłł, Tao, Teräväinen and Ziegler on higher uniformity in short intervals](https://arxiv.org/abs/2007.15644)
- [The Liouville-sign constant and binary disjunctivity](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/tree/350b2149b4089c2b8699b6be7a79f28444d5ae97)

Corrections and questions are welcome in [Issues](https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture/issues). A page, equation number or Lean declaration helps pinpoint the step under discussion.
