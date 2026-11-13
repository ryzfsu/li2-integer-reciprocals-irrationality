## Irrationality of the dilogarithm at reciprocals of integers

We prove that Li2(1/n) is irrational for every nonzero integer n.
The proof combines a determinant criterion with exact fixed-base
integerization, logarithmic-potential estimates, Frobenius nonvanishing, and a
three-form Hermite-Pade construction. The finite positive range is treated
by a common variational problem and two endpoint certificates; the negative
middle range is handled by signed contour integrals at the six bases
-2,...,-7; the two remaining tails follow from an explicit
Hermite-Pade estimate. Every numerical constant used in the argument is
given as a rational bound or an explicitly directed interval.

This project formalizes the paper's main theorem in Lean 4 with Mathlib.
The package uses Lean `v4.35.0-rc4` and Mathlib `25e572b8`. Its standalone Palomar package is intended for the `palomar`
branch of this repository; the package root contains `README.md`,
`Challenge.lean`, `Solution.lean` and `verification/`. This v1 candidate is
a format-only port of release
`f9768a9c1db0f24ef5cef62a5ada4642e6c89524`.

The formal statement is:

```lean
theorem li2_inv_irrational (n : ℤ) (hn : n ≠ 0) :
    Irrational
      (∑' k : ℕ, ((n : ℝ)⁻¹) ^ (k + 1) /
        ((k : ℝ) + 1) ^ 2)
```

Here `n` is any nonzero integer, the reciprocal is taken in the real
numbers, and `k + 1` represents the paper's positive summation index. The
conclusion is irrationality of `Li₂(1/n)`, including negative bases and
`n = ±1`, with no additional hypothesis.

| Part of the proof | Lean modules |
|---|---|
| statement, classical endpoints and final assembly | `Li2Lean/Statement.lean`, `Li2Lean/L0Endpoints.lean`, `Li2Lean/AllN/`, `Solution.lean` |
| determinant criterion | `Li2Lean/L1.lean`, `Li2Lean/Kit/EndpointCriterion.lean` |
| positive determinant, integerization and nonvanishing | `Li2Lean/P0/Source.lean`, `Li2Lean/P0/Integerization*.lean`, `Li2Lean/P0/Nonvanishing*.lean`, `Li2Lean/P0/SeedLiteral/` |
| positive energy and endpoint certificates | `Li2Lean/P0/Config*.lean`, `Li2Lean/P0/CA/`, `Li2Lean/P0/Q11FrequencyTable/`, `Li2Lean/P0/Q11CA/` |
| signed determinants, energy, arithmetic and nonvanishing | `Li2Lean/V/`, including `EnergyCertI/`, and `Li2Lean/B3/` |
| Hermite–Padé tails | `Li2Lean/B4/`, `Li2Lean/AllN/HP*ProducerAdapters.lean` |

The author's own scripts generate the numerical certificates outside Lean;
concrete certificate predicates are checked in Lean with `decide +kernel`
and connected to the mathematical bounds by proved soundness lemmas. No
external Li2 formalization is used as a source of code or certificate data;
the author's own prior n = 2 development is reused.
`RELEASE_NOTES.md` records inherited differences from the paper, including
the alpha-6 erratum; the port preserves the release's mathematical route.

`README.md` gives the full section and certificate map and reproduction
commands. The expected axiom dependencies are `propext`, `Classical.choice`
and `Quot.sound`; the original tested v1 build, axiom and static-check
receipts are retained in `verification/`. The supplied build reused project
and dependency caches; a separate clean rebuild was still running when the
receipts were frozen, and no completed clean-build result is claimed. The
v1a delta is metadata-only, documented in `verification/METADATA-ONLY-v1a.txt`;
the receipts have not been rerun or relabeled as v1a checks. The full kernel replay
was not run locally for this v1 port, so complete acceptance by nanoda and
the standalone Lean kernel is not claimed. The documented comparator command
uses `--inadvisably-no-sandbox`; acceptance under the default sandbox is not
claimed. This candidate has no claimed Palomar pass or speed improvement.
