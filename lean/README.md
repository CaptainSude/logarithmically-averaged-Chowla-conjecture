# Lean companion

[Paper](../paper/chowla-all-orders.pdf) · [GitHub Actions](https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture/actions/workflows/verify.yml) · [Workflow](../.github/workflows/verify.yml)

The companion contains two pieces of the proposed proof. The [Lean version](version.log), printed theorem types and axiom reports are included for inspection.

### Section 6 · Backward uniqueness

[`backward_orthogonality`](Backward.lean#L97) proves the scalar deduction following (6.3). If the cross sequence and the two nonnegative sequences satisfy the stated binomial bounds and Cauchy–Schwarz inequalities, the cross sequence vanishes. Constructing those sequences from the Hilbert space argument is part of the manuscript.

The namespace `Liouville.FourPoint` comes from the four-point case. The scalar lemma works independently of the order. [Read the axiom report](Backward.log).

### Appendix B · The short-interval estimate

[`short_order_of_inputs`](ShortOrderCore.lean#L108) takes the Gowers order and the following six hypotheses. Its conclusion [`ShortOrder r`](ShortOrderCore.lean#L64) is equation (1.3).

| Input | Mathematical content | Paper |
| --- | --- | --- |
| [`Prefix.FormulaInput`](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/blob/350b2149b4089c2b8699b6be7a79f28444d5ae97/Liouville/PrefixFormula.lean#L15) | Twisted prime sums | B.2 |
| [`Coeff.LinearInput`](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/blob/350b2149b4089c2b8699b6be7a79f28444d5ae97/Liouville/CoeffInput.lean#L16) | Prime counts with a congruence condition | B.3 |
| [`Launch.ChartInput`](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/blob/350b2149b4089c2b8699b6be7a79f28444d5ae97/Liouville/LaunchLocal.lean#L80) | Class-two quotient | B.6 |
| [`Launch.FactorInput`](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/blob/350b2149b4089c2b8699b6be7a79f28444d5ae97/Liouville/LaunchLocal.lean#L33) | Horizontal factorization | B.7 |
| [`Launch.SieveInput`](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/blob/350b2149b4089c2b8699b6be7a79f28444d5ae97/Liouville/LaunchLocal.lean#L51) | Local large sieve | B.8–B.11 |
| [`ChartInverseOrder r`](ShortOrderCore.lean#L59) | Interval inverse theorem | B.5 |

The [printed result](ShortOrderCore.log) includes the type of the theorem. Its arguments matter because `#print axioms` reports axioms used by the deduction, while the hypotheses appear in the type. Dirichlet GRH, equation (B.1), is an external input in the paper. The checks do not verify GRH, the derivation of these hypotheses or Theorem 1.2 in full.

## Reproduce the checks

With Git, Bash, jq and [Elan](https://github.com/leanprover/elan) installed, run these commands from a terminal.

```sh
git clone https://github.com/CaptainSude/logarithmically-averaged-Chowla-conjecture.git
cd logarithmically-averaged-Chowla-conjecture
bash scripts/verify-lean.sh
```

The [script](../scripts/verify-lean.sh) fetches the [pinned Liouville project](https://github.com/CaptainSude/binary-disjunctivity-of-liouville-sign-constant/tree/350b2149b4089c2b8699b6be7a79f28444d5ae97) into `.lake/liouville`, builds `Liouville.LaunchFinish`, checks each file separately and compares the resulting reports with those published here. The first run requires a network connection and several GB of disk space. To reuse a clean checkout at the pinned commit, pass its path as the first argument to the script.

## Rebuild the paper

From the same repository root with TeX Live, the Palatino and Latin Modern fonts, and Poppler installed, run

```sh
bash scripts/build-paper.sh
```

The output is `build/chowla-all-orders.pdf`. The script leaves the published PDF untouched.
