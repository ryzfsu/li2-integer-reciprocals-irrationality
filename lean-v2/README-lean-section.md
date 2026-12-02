## Lean formalization

The Lean 4 package formalizes the main theorem of *Irrationality of the
dilogarithm at reciprocals of integers* (Lean `v4.35.0-rc4`, Mathlib
`25e572b8`). The standalone Palomar package includes `README.md`,
`Challenge.lean`, `Solution.lean` and `verification/`. Version 2 changes
certificate checking and kernel representation while preserving the v13
proof construction.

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
| positive determinant, integerization and nonvanishing | `Li2Lean/P0/Source.lean`, `Li2Lean/P0/Integerization*.lean`, `Li2Lean/P0/Nonvanishing*.lean`, `Li2Lean/P0/SeedLiteral/PackedLU.lean`, `Li2Lean/P0/SeedLiteral/AggM1/LU.lean`, and `Li2Lean/P0/SeedLiteral/ActualSourceRow*.lean` |
| positive energy and endpoint certificates | `Li2Lean/P0/Config*.lean`, `Li2Lean/P0/CA/`, `Li2Lean/P0/Q11FrequencyTable/`, `Li2Lean/P0/Q11CA/` |
| signed determinants, energy, arithmetic and nonvanishing | `Li2Lean/V/`, including `EnergyCertI/`, and `Li2Lean/B3/` |
| Hermite–Padé tails | `Li2Lean/B4/`, `Li2Lean/AllN/HP*ProducerAdapters.lean` |

The author's own scripts generate the numerical certificates outside Lean;
concrete certificate predicates are checked in Lean with `decide +kernel`
and connected to the mathematical bounds by proved soundness lemmas. No
external Li₂ formalization is used as a source of code or certificate data.
`RELEASE_NOTES.md` records inherited differences from the paper, including
the alpha-6 erratum.

`README.md` gives the full section and certificate map and reproduction
commands. The fresh theorem axiom check returned exactly `propext`,
`Classical.choice` and `Quot.sound`. See `verification/axioms.txt`. The
`verification/` directory contains the build, declaration-coverage, whole-export
stock NanoDa (8 worker threads; CPU term divided by four), advisory checker, export-level type comparison and export receipts.
Coverage, stock NanoDa (8 worker threads; CPU term divided by four) and the advisory Lean checker passed on the same export; the 16-CPU memory
rehearsal remains pending. The integrated measured cost is
`T = 50,903.194172625 s`.

Paper concept DOI: https://doi.org/10.5281/zenodo.23296411
Code: https://github.com/ryzfsu/li2-integer-reciprocals-irrationality
Ruiyi Zhang: ryzfsu@gmail.com.
