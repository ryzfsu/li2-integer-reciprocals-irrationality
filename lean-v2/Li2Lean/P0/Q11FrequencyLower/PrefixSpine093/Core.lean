/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/- Exact original computational bodies, under a fresh helper namespace.
   Source pins and a symbolic adapter bind these to the original checker. -/
public import Li2Lean.P0.CA.Frequency.Checker
public import Li2Lean.P0.Q11NuHiF

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093
open Li2Lean.P0.CA.Frequency

def q11FrequencyTermsIWeighted : List TermI := [
  ((1 : ℤ), 1, (5 : ℤ), 4), ((-1 : ℤ), 1, (1 : ℤ), 4),
  ((1 : ℤ), 1, (2 : ℤ), 1), ((-1 : ℤ), 1, (0 : ℤ), 1),
  ((-1 : ℤ), 1, (0 : ℤ), 1), ((1 : ℤ), 1, (-1 : ℤ), 2),
  ((-4669092505312 : ℤ), 3000000000000, (-1 : ℤ), 2),
  ((4669092505312 : ℤ), 3000000000000, (-3 : ℤ), 2),
  ((-1304157351620 : ℤ), 3000000000000, (-3 : ℤ), 2),
  ((1304157351620 : ℤ), 3000000000000, (-5 : ℤ), 2),
  ((-26750143068 : ℤ), 3000000000000, (-5 : ℤ), 2),
  ((26750143068 : ℤ), 3000000000000, (-7 : ℤ), 2),
  ((0 : ℤ), 3000000000000, (-7 : ℤ), 2),
  ((0 : ℤ), 3000000000000, (-9 : ℤ), 2),
  ((224 : ℤ), 3000000000000, (8 : ℤ), 32),
  ((-224 : ℤ), 3000000000000, (12 : ℤ), 32),
  ((0 : ℤ), 3000000000000, (12 : ℤ), 32),
  ((0 : ℤ), 3000000000000, (16 : ℤ), 32),
  ((861621250600 : ℤ), 3000000000000, (16 : ℤ), 32),
  ((-861621250600 : ℤ), 3000000000000, (20 : ℤ), 32),
  ((1655513076232 : ℤ), 3000000000000, (20 : ℤ), 32),
  ((-1655513076232 : ℤ), 3000000000000, (24 : ℤ), 32),
  ((2086833534800 : ℤ), 3000000000000, (24 : ℤ), 32),
  ((-2086833534800 : ℤ), 3000000000000, (28 : ℤ), 32),
  ((2573270448992 : ℤ), 3000000000000, (28 : ℤ), 32),
  ((-2573270448992 : ℤ), 3000000000000, (32 : ℤ), 32),
  ((2999999999968 : ℤ), 3000000000000, (32 : ℤ), 32),
  ((-2999999999968 : ℤ), 3000000000000, (36 : ℤ), 32),
  ((2999999999968 : ℤ), 3000000000000, (36 : ℤ), 32),
  ((-2999999999968 : ℤ), 3000000000000, (40 : ℤ), 32)]

def q11EndValsWeighted (p : ℤ) (q : ℕ) : List ℤ :=
  q11FrequencyTermsIWeighted.map (endVal p q)

def q11RowLowerVWeightedTight (ln : ℤ) (ld : ℕ) (hn : ℤ) (hd : ℕ)
    (vl vh : List ℤ) : ℚ :=
  ((termsLowV ln ld hn hd q11FrequencyTermsIWeighted vl vh : ℤ) : ℚ) / twoE +
    (-1 / 2 - l2hi / 2 +
      (ln : ℚ) / ld * (2397895272 / 1000000000 : ℚ) -
      q11NuHiF ((hn : ℚ) / hd))

def q11ChainCheckWeightedTight : List RowI → ℤ → ℕ → List ℤ → Bool
  | [], _, _, _ => true
  | r :: rs, ln, ld, vl =>
      (decide (r.1 = ln) && decide (r.2.1 = ld) && decide (0 < ld) &&
        decide (0 < r.2.2.2.1) && decide ((ld : ℤ) ≤ 2 * ln) &&
        decide (10 * r.2.2.1 ≤ 81 * (r.2.2.2.1 : ℤ)) &&
        decide (r.2.2.2.2 ≤
          q11RowLowerVWeightedTight ln ld r.2.2.1 r.2.2.2.1 vl
            (q11EndValsWeighted r.2.2.1 r.2.2.2.1))) &&
      q11ChainCheckWeightedTight rs r.2.2.1 r.2.2.2.1
        (q11EndValsWeighted r.2.2.1 r.2.2.2.1)

def q11ShardCheckWeightedTight : List RowI → Bool
  | [] => true
  | r :: rs =>
      q11ChainCheckWeightedTight (r :: rs) r.1 r.2.1
        (q11EndValsWeighted r.1 r.2.1)

end Li2Lean.P0.Q11Data.PrefixSpine093
end
