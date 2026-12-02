/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G029.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G029082F04U : Rat := ((34543138108222655195509 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082F04LogArgument : Rat := ((1193295530638389539062614332050031151013769081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082F04AtanArgument : Rat := ((34543138108222655195509 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082F04U_exact : q11EdgeS000G029082X + frequencyEdge 4 = q11EdgeS000G029082F04U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 2 + (9 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (34543138108222655195509 : Int) * 5002560602377731205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G029082X + frequencyEdge 4) = N3.frac (34543138108222655195509) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082F04U = N3.frac (34543138108222655195509) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34543138108222655195509 : Int) * 5002560602377731205000 = (34543138108222655195509 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X + frequencyEdge 4) = q11EdgeS000G029082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082F04LogArgument_exact : q11EdgeS000G029082F04U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082F04LogArgument := by
  have hBridge1 : q11EdgeS000G029082F04U = N3.frac (34543138108222655195509) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34543138108222655195509 : Int) * (34543138108222655195509 : Int) * (25025612580461848892700651683230752025000000 : Int) = (1193228390363744238001911832050031151013769081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082F04U * q11EdgeS000G029082F04U) = N3.frac (1193228390363744238001911832050031151013769081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04U ^ 2) = (q11EdgeS000G029082F04U * q11EdgeS000G029082F04U) := pow_two q11EdgeS000G029082F04U
  have hBridge8 : (q11EdgeS000G029082F04U ^ 2) = N3.frac (1193228390363744238001911832050031151013769081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1193228390363744238001911832050031151013769081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (1193295530638389539062614332050031151013769081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082F04U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (1193295530638389539062614332050031151013769081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082F04LogArgument = N3.frac (1193295530638389539062614332050031151013769081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193295530638389539062614332050031151013769081 : Int) * 25025612580461848892700651683230752025000000 = (1193295530638389539062614332050031151013769081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082F04U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082F04AtanArgument_exact : q11EdgeS000G029082F04U / q11EdgeS000G029082Y = q11EdgeS000G029082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G029082F04U = N3.frac (34543138108222655195509) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34543138108222655195509 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (34543138108222655195509 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082F04U / q11EdgeS000G029082Y) = N3.frac (34543138108222655195509) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082F04AtanArgument = N3.frac (34543138108222655195509) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34543138108222655195509 : Int) * 259114404550000000000 = (34543138108222655195509 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082F04U / q11EdgeS000G029082Y) = q11EdgeS000G029082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082F04LogK : Int := 6
def q11EdgeS000G029082F04LogDown : Rat := ((819187184661 : Rat) / 1099511627776)
def q11EdgeS000G029082F04LogUp : Rat := ((409593592331 : Rat) / 549755813888)
def q11EdgeS000G029082F04LogY : Rat := ((-280324443115 : Rat) / 1918698812437)
theorem q11EdgeS000G029082F04LogK_exact : logRed q11EdgeS000G029082F04LogArgument = q11EdgeS000G029082F04LogK := by
  have hBridge1 : q11EdgeS000G029082F04LogArgument = N3.frac (1193295530638389539062614332050031151013769081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5818063417128694144213555528938622995125321 : Int) * 1193295530638389539062614332050031151013769081 + (-277422542617426697413014903295186206937717686 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082F04LogArgument.num = (1193295530638389539062614332050031151013769081 : Int) ∧ q11EdgeS000G029082F04LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (5818063417128694144213555528938622995125321) (-277422542617426697413014903295186206937717686) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1193295530638389539062614332050031151013769081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1193295530638389539062614332050031151013769081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1193295530638389539062614332050031151013769081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800819602574779164566420853863384064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1193295530638389539062614332050031151013769081 : Int) * 1 * (800819602574779164566420853863384064800000000 : Int) = (1193295530638389539062614332050031151013769081 : Int) * 25025612580461848892700651683230752025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082F04LogArgument / pow2z (5 : Int)) = N3.frac (1193295530638389539062614332050031151013769081) (800819602574779164566420853863384064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (800819602574779164566420853863384064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800819602574779164566420853863384064799999999 rfl
  have hInt41 : (4 : Int) * 800819602574779164566420853863384064800000000 < (1193295530638389539062614332050031151013769081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376608181616051958922159580696557193841307242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G029082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193295530638389539062614332050031151013769081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G029082F04LogDown_exact : rdn (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK) = q11EdgeS000G029082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogArgument = N3.frac (1193295530638389539062614332050031151013769081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601639205149558329132841707726768129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193295530638389539062614332050031151013769081 : Int) * 1 * (1601639205149558329132841707726768129600000000 : Int) = (1193295530638389539062614332050031151013769081 : Int) * 25025612580461848892700651683230752025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK) = N3.frac (1193295530638389539062614332050031151013769081) (1601639205149558329132841707726768129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601639205149558329132841707726768129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819187184661 : Int) * 1601639205149558329132841707726768129600000000 ≤ (1193295530638389539062614332050031151013769081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892861439969605391186123607291334773689593856 rfl
  have hInt18 : (1193295530638389539062614332050031151013769081 : Int) * 1099511627776 < ((819187184661 : Int)+1) * 1601639205149558329132841707726768129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708777765179952937946718100435433355910406143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK)) = N3.frac (819187184661) 1099511627776 := root129_rdn_cert (819187184661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F04LogDown = N3.frac (819187184661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819187184661 : Int) * 1099511627776 = (819187184661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK)) = q11EdgeS000G029082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F04LogUp_exact : rup (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK) = q11EdgeS000G029082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogArgument = N3.frac (1193295530638389539062614332050031151013769081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601639205149558329132841707726768129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193295530638389539062614332050031151013769081 : Int) * 1 * (1601639205149558329132841707726768129600000000 : Int) = (1193295530638389539062614332050031151013769081 : Int) * 25025612580461848892700651683230752025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK) = N3.frac (1193295530638389539062614332050031151013769081) (1601639205149558329132841707726768129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601639205149558329132841707726768129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819187184662 : Int)-1) * 1601639205149558329132841707726768129600000000 < (1193295530638389539062614332050031151013769081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892861439969605391186123607291334773689593855 rfl
  have hInt18 : (1193295530638389539062614332050031151013769081 : Int) * 1099511627776 ≤ (819187184662 : Int) * 1601639205149558329132841707726768129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708777765179952937946718100435433355910406144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK)) = N3.frac (819187184662) 1099511627776 := root129_rup_cert (819187184662 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F04LogUp = N3.frac (409593592331) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819187184662 : Int) * 549755813888 = (409593592331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082F04LogArgument / pow2z q11EdgeS000G029082F04LogK)) = q11EdgeS000G029082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F04LogY_exact : logCoordinate q11EdgeS000G029082F04LogDown = q11EdgeS000G029082F04LogY := by
  have hBridge1 : q11EdgeS000G029082F04LogDown = N3.frac (819187184661) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819187184661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280324443115 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082F04LogDown - (1 : Rat)) = N3.frac (-280324443115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819187184661 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918698812437 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082F04LogDown + (1 : Rat)) = N3.frac (1918698812437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280324443115 : Int) * 1099511627776 * (1918698812437 : Int) = (-280324443115 : Int) * 1099511627776 * (1918698812437 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082F04LogDown - (1 : Rat)) / (q11EdgeS000G029082F04LogDown + (1 : Rat))) = N3.frac (-280324443115) (1918698812437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082F04LogDown = ((q11EdgeS000G029082F04LogDown - (1 : Rat)) / (q11EdgeS000G029082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082F04LogDown = N3.frac (-280324443115) (1918698812437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt23 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280324443115 : Int) * 1918698812437 = (-280324443115 : Int) * 1918698812437 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082F04LogDown = q11EdgeS000G029082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082F04LogH0 : Rat := ((471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332 : Rat) / 468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357)
def q11EdgeS000G029082F04LogH1 : Rat := ((42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591 : Rat) / 127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053)
def q11EdgeS000G029082F04LogH2 : Rat := ((35112025840347831730014775666080397207623900268552900830013757359371901359712 : Rat) / 172879731532221795815805841351922641861661449762144370785071829982204180779185)
def q11EdgeS000G029082F04LogH3 : Rat := ((1364386101808426823344539448372712650509650700709439 : Rat) / 9392051420242287052876448441413470113233997016551973)
def q11EdgeS000G029082F04LogH4 : Rat := ((41202692601988309002797684 : Rat) / 364459108151868256482017931)
def q11EdgeS000G029082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F04LogP1 : Rat := ((78581793407734870903225 : Rat) / 3681405132847154105878969)
def q11EdgeS000G029082F04LogP2 : Rat := ((6175098255175923614645624915319556727315400625 : Rat) / 13552743752153372370673085774045411418808076502961)
def q11EdgeS000G029082F04LogP3 : Rat := ((485250295360698497958779429130021513352531292434897572861746479515625 : Rat) / 49893140413339623612065177879342753784029278430633296041867772000636127209)
def q11EdgeS000G029082F04LogP4 : Rat := ((38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625 : Rat) / 183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521)
def q11EdgeS000G029082F04LogP5 : Rat := ((2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625 : Rat) / 676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849)
def q11EdgeS000G029082F04LogP6 : Rat := ((235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625 : Rat) / 2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681)
theorem q11EdgeS000G029082F04LogH6_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 6 0 = q11EdgeS000G029082F04LogH6 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082F04LogH5_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 5 1 = q11EdgeS000G029082F04LogH5 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78581793407734870903225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681405132847154105878969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH6)) = q11EdgeS000G029082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 5 0 q11EdgeS000G029082F04LogH6 q11EdgeS000G029082F04LogH5 q11EdgeS000G029082F04LogH6_exact hBridge32
theorem q11EdgeS000G029082F04LogH4_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 4 2 = q11EdgeS000G029082F04LogH4 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH4 = N3.frac (41202692601988309002797684) (364459108151868256482017931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40495456461318695164668659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78581793407734870903225 : Int) * (1 : Int) * (40495456461318695164668659 : Int) = (78581793407734870903225 : Int) * 3681405132847154105878969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH5) = N3.frac (78581793407734870903225) (40495456461318695164668659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40495456461318695164668659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364459108151868256482017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40495456461318695164668659 + (78581793407734870903225 : Int) * 9) * (364459108151868256482017931 : Int) = (41202692601988309002797684 : Int) * 9 * 40495456461318695164668659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH5)) = N3.frac (41202692601988309002797684) (364459108151868256482017931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364459108151868256482017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364459108151868256482017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41202692601988309002797684 : Int) * 364459108151868256482017931 = (41202692601988309002797684 : Int) * 364459108151868256482017931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH5)) = q11EdgeS000G029082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 4 1 q11EdgeS000G029082F04LogH5 q11EdgeS000G029082F04LogH4 q11EdgeS000G029082F04LogH5_exact hBridge32
theorem q11EdgeS000G029082F04LogH3_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 3 3 = q11EdgeS000G029082F04LogH3 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH3 = N3.frac (1364386101808426823344539448372712650509650700709439) (9392051420242287052876448441413470113233997016551973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F04LogH4 = N3.frac (41202692601988309002797684) (364459108151868256482017931) := rfl
  have hInt19 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364459108151868256482017931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341721631463183864696635491630495730461999573793139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78581793407734870903225 : Int) * (41202692601988309002797684 : Int) * (1341721631463183864696635491630495730461999573793139 : Int) = (3237781477891851235414850963173845721093018130900 : Int) * 3681405132847154105878969 * 364459108151868256482017931 := rfl
  have hBridge23 : ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH4) = N3.frac (3237781477891851235414850963173845721093018130900) (1341721631463183864696635491630495730461999573793139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341721631463183864696635491630495730461999573793139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9392051420242287052876448441413470113233997016551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341721631463183864696635491630495730461999573793139 + (3237781477891851235414850963173845721093018130900 : Int) * 7) * (9392051420242287052876448441413470113233997016551973 : Int) = (1364386101808426823344539448372712650509650700709439 : Int) * 7 * 1341721631463183864696635491630495730461999573793139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH4)) = N3.frac (1364386101808426823344539448372712650509650700709439) (9392051420242287052876448441413470113233997016551973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9392051420242287052876448441413470113233997016551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9392051420242287052876448441413470113233997016551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1364386101808426823344539448372712650509650700709439 : Int) * 9392051420242287052876448441413470113233997016551973 = (1364386101808426823344539448372712650509650700709439 : Int) * 9392051420242287052876448441413470113233997016551973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH4)) = q11EdgeS000G029082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 3 2 q11EdgeS000G029082F04LogH4 q11EdgeS000G029082F04LogH3 q11EdgeS000G029082F04LogH4_exact hBridge32
theorem q11EdgeS000G029082F04LogH2_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 2 4 = q11EdgeS000G029082F04LogH2 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH2 = N3.frac (35112025840347831730014775666080397207623900268552900830013757359371901359712) (172879731532221795815805841351922641861661449762144370785071829982204180779185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F04LogH3 = N3.frac (1364386101808426823344539448372712650509650700709439) (9392051420242287052876448441413470113233997016551973) := rfl
  have hInt19 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9392051420242287052876448441413470113233997016551973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34575946306444359163161168270384528372332289952428874157014365996440836155837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78581793407734870903225 : Int) * (1364386101808426823344539448372712650509650700709439 : Int) * (34575946306444359163161168270384528372332289952428874157014365996440836155837 : Int) = (107215906780694513370721479139173767058322063224805334599878272586213040775 : Int) * 3681405132847154105878969 * 9392051420242287052876448441413470113233997016551973 := rfl
  have hBridge23 : ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH3) = N3.frac (107215906780694513370721479139173767058322063224805334599878272586213040775) (34575946306444359163161168270384528372332289952428874157014365996440836155837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34575946306444359163161168270384528372332289952428874157014365996440836155837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172879731532221795815805841351922641861661449762144370785071829982204180779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34575946306444359163161168270384528372332289952428874157014365996440836155837 + (107215906780694513370721479139173767058322063224805334599878272586213040775 : Int) * 5) * (172879731532221795815805841351922641861661449762144370785071829982204180779185 : Int) = (35112025840347831730014775666080397207623900268552900830013757359371901359712 : Int) * 5 * 34575946306444359163161168270384528372332289952428874157014365996440836155837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH3)) = N3.frac (35112025840347831730014775666080397207623900268552900830013757359371901359712) (172879731532221795815805841351922641861661449762144370785071829982204180779185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172879731532221795815805841351922641861661449762144370785071829982204180779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172879731532221795815805841351922641861661449762144370785071829982204180779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35112025840347831730014775666080397207623900268552900830013757359371901359712 : Int) * 172879731532221795815805841351922641861661449762144370785071829982204180779185 = (35112025840347831730014775666080397207623900268552900830013757359371901359712 : Int) * 172879731532221795815805841351922641861661449762144370785071829982204180779185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH3)) = q11EdgeS000G029082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 2 3 q11EdgeS000G029082F04LogH3 q11EdgeS000G029082F04LogH2 q11EdgeS000G029082F04LogH3_exact hBridge32
theorem q11EdgeS000G029082F04LogH1_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 1 5 = q11EdgeS000G029082F04LogH1 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH1 = N3.frac (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591) (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F04LogH2 = N3.frac (35112025840347831730014775666080397207623900268552900830013757359371901359712) (172879731532221795815805841351922641861661449762144370785071829982204180779185) := rfl
  have hInt19 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172879731532221795815805841351922641861661449762144370785071829982204180779185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78581793407734870903225 : Int) * (35112025840347831730014775666080397207623900268552900830013757359371901359712 : Int) * (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) = (551833192142652336834355290640197372671665853750085843064229739215726933997905679417936232613174240 : Int) * 3681405132847154105878969 * 172879731532221795815805841351922641861661449762144370785071829982204180779185 := rfl
  have hBridge23 : ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH2) = N3.frac (551833192142652336834355290640197372671665853750085843064229739215726933997905679417936232613174240) (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 + (551833192142652336834355290640197372671665853750085843064229739215726933997905679417936232613174240 : Int) * 3) * (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) = (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591 : Int) * 3 * 127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH2)) = N3.frac (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591) (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591 : Int) * 127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 = (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591 : Int) * 127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH2)) = q11EdgeS000G029082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 1 4 q11EdgeS000G029082F04LogH2 q11EdgeS000G029082F04LogH1 q11EdgeS000G029082F04LogH2_exact hBridge32
theorem q11EdgeS000G029082F04LogH0_exact : hsum (q11EdgeS000G029082F04LogY ^ 2) 0 6 = q11EdgeS000G029082F04LogH0 := by
  have hBridge1 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt2 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge6 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge8 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F04LogH0 = N3.frac (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332) (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F04LogH1 = N3.frac (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591) (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053) := rfl
  have hInt19 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78581793407734870903225 : Int) * (42981188594006606794790309284608399629151769551331945697319488674836786182412410199437716091261471591 : Int) * (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) = (3377538882513117598425056231045636201363357047757136554396896972657286356334036702556479880940138515393878034694720847780975 : Int) * 3681405132847154105878969 * 127288066205591863373867861981904606769440311092745579562765776806863177745243513560059339575944892053 := rfl
  have hBridge23 : ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH1) = N3.frac (3377538882513117598425056231045636201363357047757136554396896972657286356334036702556479880940138515393878034694720847780975) (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 + (3377538882513117598425056231045636201363357047757136554396896972657286356334036702556479880940138515393878034694720847780975 : Int) * 1) * (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) = (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332 : Int) * 1 * 468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH1)) = N3.frac (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332) (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332 : Int) * 468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 = (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332 : Int) * 468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F04LogY ^ 2) * q11EdgeS000G029082F04LogH1)) = q11EdgeS000G029082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 0 5 q11EdgeS000G029082F04LogH1 q11EdgeS000G029082F04LogH0 q11EdgeS000G029082F04LogH1_exact hBridge32
theorem q11EdgeS000G029082F04LogP0_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F04LogP0 := by
  have hBridge1 : q11EdgeS000G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082F04LogP1_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F04LogP1 := by
  have hBridge1 : q11EdgeS000G029082F04LogP1 = N3.frac (78581793407734870903225) (3681405132847154105878969) := rfl
  have hBridge2 : q11EdgeS000G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt4 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge8 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge10 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78581793407734870903225 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1 * 3681405132847154105878969 := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogP0 * (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78581793407734870903225 : Int) * 3681405132847154105878969 = (78581793407734870903225 : Int) * 3681405132847154105878969 := rfl
  have hBridge19 : (q11EdgeS000G029082F04LogP0 * (q11EdgeS000G029082F04LogY ^ 2)) = q11EdgeS000G029082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 0 q11EdgeS000G029082F04LogP0 q11EdgeS000G029082F04LogP1 q11EdgeS000G029082F04LogP0_exact hBridge19
theorem q11EdgeS000G029082F04LogP2_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F04LogP2 := by
  have hBridge1 : q11EdgeS000G029082F04LogP2 = N3.frac (6175098255175923614645624915319556727315400625) (13552743752153372370673085774045411418808076502961) := rfl
  have hBridge2 : q11EdgeS000G029082F04LogP1 = N3.frac (78581793407734870903225) (3681405132847154105878969) := rfl
  have hBridge3 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt4 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge8 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge10 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge9.trans hBridge8
  have hInt11 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13552743752153372370673085774045411418808076502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78581793407734870903225 : Int) * (78581793407734870903225 : Int) * (13552743752153372370673085774045411418808076502961 : Int) = (6175098255175923614645624915319556727315400625 : Int) * 3681405132847154105878969 * 3681405132847154105878969 := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogP1 * (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (6175098255175923614645624915319556727315400625) (13552743752153372370673085774045411418808076502961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13552743752153372370673085774045411418808076502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13552743752153372370673085774045411418808076502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6175098255175923614645624915319556727315400625 : Int) * 13552743752153372370673085774045411418808076502961 = (6175098255175923614645624915319556727315400625 : Int) * 13552743752153372370673085774045411418808076502961 := rfl
  have hBridge19 : (q11EdgeS000G029082F04LogP1 * (q11EdgeS000G029082F04LogY ^ 2)) = q11EdgeS000G029082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 1 q11EdgeS000G029082F04LogP1 q11EdgeS000G029082F04LogP2 q11EdgeS000G029082F04LogP1_exact hBridge19
theorem q11EdgeS000G029082F04LogP3_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F04LogP3 := by
  have hBridge1 : q11EdgeS000G029082F04LogP3 = N3.frac (485250295360698497958779429130021513352531292434897572861746479515625) (49893140413339623612065177879342753784029278430633296041867772000636127209) := rfl
  have hBridge2 : q11EdgeS000G029082F04LogP2 = N3.frac (6175098255175923614645624915319556727315400625) (13552743752153372370673085774045411418808076502961) := rfl
  have hBridge3 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt4 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge8 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge10 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge9.trans hBridge8
  have hInt11 : (13552743752153372370673085774045411418808076502961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49893140413339623612065177879342753784029278430633296041867772000636127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6175098255175923614645624915319556727315400625 : Int) * (78581793407734870903225 : Int) * (49893140413339623612065177879342753784029278430633296041867772000636127209 : Int) = (485250295360698497958779429130021513352531292434897572861746479515625 : Int) * 13552743752153372370673085774045411418808076502961 * 3681405132847154105878969 := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogP2 * (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (485250295360698497958779429130021513352531292434897572861746479515625) (49893140413339623612065177879342753784029278430633296041867772000636127209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49893140413339623612065177879342753784029278430633296041867772000636127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49893140413339623612065177879342753784029278430633296041867772000636127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485250295360698497958779429130021513352531292434897572861746479515625 : Int) * 49893140413339623612065177879342753784029278430633296041867772000636127209 = (485250295360698497958779429130021513352531292434897572861746479515625 : Int) * 49893140413339623612065177879342753784029278430633296041867772000636127209 := rfl
  have hBridge19 : (q11EdgeS000G029082F04LogP2 * (q11EdgeS000G029082F04LogY ^ 2)) = q11EdgeS000G029082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 2 q11EdgeS000G029082F04LogP2 q11EdgeS000G029082F04LogP3 q11EdgeS000G029082F04LogP2_exact hBridge19
theorem q11EdgeS000G029082F04LogP4_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F04LogP4 := by
  have hBridge1 : q11EdgeS000G029082F04LogP4 = N3.frac (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625) (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521) := rfl
  have hBridge2 : q11EdgeS000G029082F04LogP3 = N3.frac (485250295360698497958779429130021513352531292434897572861746479515625) (49893140413339623612065177879342753784029278430633296041867772000636127209) := rfl
  have hBridge3 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt4 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge8 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge10 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge9.trans hBridge8
  have hInt11 : (49893140413339623612065177879342753784029278430633296041867772000636127209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485250295360698497958779429130021513352531292434897572861746479515625 : Int) * (78581793407734870903225 : Int) * (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 : Int) = (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625 : Int) * 49893140413339623612065177879342753784029278430633296041867772000636127209 * 3681405132847154105878969 := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogP3 * (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625) (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625 : Int) * 183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 = (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625 : Int) * 183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 := rfl
  have hBridge19 : (q11EdgeS000G029082F04LogP3 * (q11EdgeS000G029082F04LogY ^ 2)) = q11EdgeS000G029082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 3 q11EdgeS000G029082F04LogP3 q11EdgeS000G029082F04LogP4 q11EdgeS000G029082F04LogP3_exact hBridge19
theorem q11EdgeS000G029082F04LogP5_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F04LogP5 := by
  have hBridge1 : q11EdgeS000G029082F04LogP5 = N3.frac (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625) (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849) := rfl
  have hBridge2 : q11EdgeS000G029082F04LogP4 = N3.frac (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625) (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521) := rfl
  have hBridge3 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt4 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge8 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge10 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge9.trans hBridge8
  have hInt11 : (183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38131838461076736236653930834138617361637434768102879136539201415385673061936986304250390625 : Int) * (78581793407734870903225 : Int) * (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 : Int) = (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625 : Int) * 183676863211532270380761705601593949162251531158363029672100688032991598477984868052033679041767521 * 3681405132847154105878969 := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogP4 * (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625) (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625 : Int) * 676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 = (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625 : Int) * 676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 := rfl
  have hBridge19 : (q11EdgeS000G029082F04LogP4 * (q11EdgeS000G029082F04LogY ^ 2)) = q11EdgeS000G029082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 4 q11EdgeS000G029082F04LogP4 q11EdgeS000G029082F04LogP5 q11EdgeS000G029082F04LogP4_exact hBridge19
theorem q11EdgeS000G029082F04LogP6_exact : (q11EdgeS000G029082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F04LogP6 := by
  have hBridge1 : q11EdgeS000G029082F04LogP6 = N3.frac (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625) (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681) := rfl
  have hBridge2 : q11EdgeS000G029082F04LogP5 = N3.frac (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625) (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849) := rfl
  have hBridge3 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hInt4 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge8 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge10 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge9.trans hBridge8
  have hInt11 : (676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2996468252205450876294091108927012973816646429589898569782421851791390522825522040987542826586238548590152822265625 : Int) * (78581793407734870903225 : Int) * (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 : Int) = (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625 : Int) * 676188947012199510587967052043990611917559431668145689718477461903078351618066760005906854481963360445631584704487061165849 * 3681405132847154105878969 := rfl
  have hBridge15 : (q11EdgeS000G029082F04LogP5 * (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625) (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625 : Int) * 2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 = (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625 : Int) * 2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 := rfl
  have hBridge19 : (q11EdgeS000G029082F04LogP5 * (q11EdgeS000G029082F04LogY ^ 2)) = q11EdgeS000G029082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04LogY ^ 2) 5 q11EdgeS000G029082F04LogP5 q11EdgeS000G029082F04LogP6 q11EdgeS000G029082F04LogP5_exact hBridge19
def q11EdgeS000G029082F04LogPositive : QI := ⟨((4249144388403 : Rat) / 1099511627776), ((4249144388467 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082F04LogPositive_exact : logPos q11EdgeS000G029082F04LogArgument q11EdgeS000G029082F04LogK = q11EdgeS000G029082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082F04LogArgument q11EdgeS000G029082F04LogK q11EdgeS000G029082F04LogDown q11EdgeS000G029082F04LogUp q11EdgeS000G029082F04LogY q11EdgeS000G029082F04LogH0 q11EdgeS000G029082F04LogP6 q11EdgeS000G029082F04LogPositive
    q11EdgeS000G029082F04LogDown_exact q11EdgeS000G029082F04LogUp_exact q11EdgeS000G029082F04LogY_exact q11EdgeS000G029082F04LogH0_exact q11EdgeS000G029082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04LogDown = N3.frac (819187184661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082F04LogUp = N3.frac (409593592331) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082F04LogY = N3.frac (-280324443115) (1918698812437) := rfl
  have hBridge7 : q11EdgeS000G029082F04LogH0 = N3.frac (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332) (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357) := rfl
  have hBridge8 : q11EdgeS000G029082F04LogP6 = N3.frac (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625) (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819187184661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819187184660 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918698812437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918698812436 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280324443115 : Int) * 1 < (0 : Int) * 1918698812437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280324443114 rfl
  have hBridge16 : q11EdgeS000G029082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082F04LogY) = N3.frac (280324443115) (1918698812437) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280324443115) (1918698812437))
  have hInt18 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280324443115 : Int) * (471976479161967378435886223297531130260232043193782099529301778071490584027654301386649930036940747304216566234904254235714332 : Int) * (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) = (-132306543684456907247836265277380953044576072538975593081207024562669916625518305795947013933059126366306446421157047343971000062124224180 : Int) * 1918698812437 * 468598940279454260837461167066485494058868686146024962974904881098833297671320264684093450156000608788822688200209533387933357 := rfl
  have hBridge22 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0) = N3.frac (-132306543684456907247836265277380953044576072538975593081207024562669916625518305795947013933059126366306446421157047343971000062124224180) (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132306543684456907247836265277380953044576072538975593081207024562669916625518305795947013933059126366306446421157047343971000062124224180 : Int) * (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) = (-264613087368913814495672530554761906089152145077951186162414049125339833251036611591894027866118252732612892842314094687942000124248448360 : Int) * 1 * 899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) = N3.frac (-264613087368913814495672530554761906089152145077951186162414049125339833251036611591894027866118252732612892842314094687942000124248448360) (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4776265804456820881263513392174483629783316614598551082227739155168071744335416630527046819617842574723429680737151103144214156662332668548995396117115805642597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280324443115 : Int) * (235467849147645130211212638080268673424016045912267513381980247025905566963886807169595573020707285762477718859393092082573497734619140625 : Int) * (4776265804456820881263513392174483629783316614598551082227739155168071744335416630527046819617842574723429680737151103144214156662332668548995396117115805642597 : Int) = (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * 1918698812437 * 2489325460305223587697791665881611371838933751893591641338984478353309955192185828125723367950311454578178774150659649671152185899221353826030129681 := rfl
  have hBridge32 : ((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) = N3.frac (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875) (4776265804456820881263513392174483629783316614598551082227739155168071744335416630527046819617842574723429680737151103144214156662332668548995396117115805642597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918698812437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280324443115 : Int) * (-280324443115 : Int) * (3681405132847154105878969 : Int) = (78581793407734870903225 : Int) * 1918698812437 * 1918698812437 := rfl
  have hBridge37 : (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) = N3.frac (78581793407734870903225) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082F04LogY ^ 2) = (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogY) := pow_two q11EdgeS000G029082F04LogY
  have hBridge39 : (q11EdgeS000G029082F04LogY ^ 2) = N3.frac (78581793407734870903225) (3681405132847154105878969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681405132847154105878969 - (78581793407734870903225 : Int) * 1) * (3681405132847154105878969 : Int) = (3602823339439419234975744 : Int) * 1 * 3681405132847154105878969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2)) = N3.frac (3602823339439419234975744) (3681405132847154105878969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4776265804456820881263513392174483629783316614598551082227739155168071744335416630527046819617842574723429680737151103144214156662332668548995396117115805642597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681405132847154105878969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4674313555475198819793306019617861864024538662481584140098167154804485449444505260532077019786185300429565149856445696064670485060157366769818844619277097500672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3602823339439419234975744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * 3681405132847154105878969 * (4674313555475198819793306019617861864024538662481584140098167154804485449444505260532077019786185300429565149856445696064670485060157366769818844619277097500672 : Int) = (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * 4776265804456820881263513392174483629783316614598551082227739155168071744335416630527046819617842574723429680737151103144214156662332668548995396117115805642597 * (3602823339439419234975744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))) = N3.frac (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875) (4674313555475198819793306019617861864024538662481584140098167154804485449444505260532077019786185300429565149856445696064670485060157366769818844619277097500672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4674313555475198819793306019617861864024538662481584140098167154804485449444505260532077019786185300429565149856445696064670485060157366769818844619277097500672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * (2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 : Int) = (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * 1 * 4674313555475198819793306019617861864024538662481584140098167154804485449444505260532077019786185300429565149856445696064670485060157366769818844619277097500672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2)))) = N3.frac (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875) (2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G029082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G029082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409593592331 : Int) * 1099511627776 - (819187184661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G029082F04LogUp - q11EdgeS000G029082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819187184661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819187184661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819187184661 : Int) = (1 : Int) * 1099511627776 * (819187184661 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082F04LogUp - q11EdgeS000G029082F04LogDown) / q11EdgeS000G029082F04LogDown) = N3.frac (1) (819187184661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-264613087368913814495672530554761906089152145077951186162414049125339833251036611591894027866118252732612892842314094687942000124248448360 : Int) * 2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 - (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * 899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009) * (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) = (-158892367864221853667748457559977526475900702572471813116445905103396655183680350387276871773438245685094529431209115332128105038039930928867042996899018254924765 : Int) * 899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 * 2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) = N3.frac (-158892367864221853667748457559977526475900702572471813116445905103396655183680350387276871773438245685094529431209115332128105038039930928867042996899018254924765) (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-158892367864221853667748457559977526475900702572471813116445905103396655183680350387276871773438245685094529431209115332128105038039930928867042996899018254924765 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616) * (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 : Int) = (994882013665723835819414503621957910849705464790180155175849824718127821856344696316312870237568075297645910351138093805124802864572917376293101388679183148524016163678156881791 : Int) * 539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogK : Rat) * L2.lo)) = N3.frac (994882013665723835819414503621957910849705464790180155175849824718127821856344696316312870237568075297645910351138093805124802864572917376293101388679183148524016163678156881791) (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-264613087368913814495672530554761906089152145077951186162414049125339833251036611591894027866118252732612892842314094687942000124248448360 : Int) * 2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 + (66007393683800448540099845098701358547167098337180662835709423023467113037729910535712268366799088244789734701854901524925331348514824652322998046875 : Int) * 899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009) * (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) = (-158892367833726437785832650334451398040300674923680613684668438873298901746838544163845653105939177699633350662116257899871140533524427845853194007525793157268515 : Int) * 899100230223425575179296378332569772474038567076104570828106889997366135868194709403262613778248420472563116769103964605993633301598761009 * 2337156777737599409896653009808930932012269331240792070049083577402242724722252630266038509893092650214782574928222848032335242530078683384909422309638548750336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) = N3.frac (-158892367833726437785832650334451398040300674923680613684668438873298901746838544163845653105939177699633350662116257899871140533524427845853194007525793157268515) (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819187184661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-158892367833726437785832650334451398040300674923680613684668438873298901746838544163845653105939177699633350662116257899871140533524427845853194007525793157268515 : Int) * 819187184661 + (1 : Int) * 539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616) * (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) = (-158892367833067390347388160330229946557637484705540597615610805341602631286229527488911587809990849319579666444585665396094008892145153745694971810952306230477859 : Int) * 539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 * 819187184661 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogUp - q11EdgeS000G029082F04LogDown) / q11EdgeS000G029082F04LogDown)) = N3.frac (-158892367833067390347388160330229946557637484705540597615610805341602631286229527488911587809990849319579666444585665396094008892145153745694971810952306230477859) (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-158892367833067390347388160330229946557637484705540597615610805341602631286229527488911587809990849319579666444585665396094008892145153745694971810952306230477859 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616) * (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 : Int) = (994882013680579441575983219920868000676470515172091620712255438166697006019695208218475799953636552218280939362547508263033330617804583011661871907980312050777353289132658524289 : Int) * 539883215657385463686126845265863045294834215516622968181338306379918069410840357591454895785304402199614774808419477895469441024448175861914076553526504761327616 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogUp - q11EdgeS000G029082F04LogDown) / q11EdgeS000G029082F04LogDown)) + ((q11EdgeS000G029082F04LogK : Rat) * L2.hi)) = N3.frac (994882013680579441575983219920868000676470515172091620712255438166697006019695208218475799953636552218280939362547508263033330617804583011661871907980312050777353289132658524289) (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249144388403 : Int) * 257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 ≤ (994882013665723835819414503621957910849705464790180155175849824718127821856344696316312870237568075297645910351138093805124802864572917376293101388679183148524016163678156881791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2827328775993911576855514934385364537528351280043149441833300781291385946239296667994697821553799856131447071345555466342109141207447220195763595845066130705120473518824226816 rfl
  have hInt115 : (994882013665723835819414503621957910849705464790180155175849824718127821856344696316312870237568075297645910351138093805124802864572917376293101388679183148524016163678156881791 : Int) * 1099511627776 < ((4249144388403 : Int)+1) * 257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254609049539638652818155836300939039842714099203576048490094526281276358027893411686695327405661205160011767539907933978137566640256259684174580830084244077294879526481175773183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogK : Rat) * L2.lo))) = N3.frac (4249144388403) 1099511627776 := root129_rdn_cert (4249144388403 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249144388467 : Int)-1) * 257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 < (994882013680579441575983219920868000676470515172091620712255438166697006019695208218475799953636552218280939362547508263033330617804583011661871907980312050777353289132658524289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118246761894527616904515427205766286304379909063094710750520733437365539165903577602055670595517195778858293148409706931543262081072063957449129993265220163276945243360423051263 rfl
  have hInt119 : (994882013680579441575983219920868000676470515172091620712255438166697006019695208218475799953636552218280939362547508263033330617804583011661871907980312050777353289132658524289 : Int) * 1099511627776 ≤ (4249144388467 : Int) * 257436378315632564395011351235324404380242450483619197931927827062567743974132708354690025227215005016143214611253489444479675781463706904370344425929310208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139189616421104947490495924029558118075862541420524487181407093625202204808229130752634354631697809237284921462843782512936413700391642946921214432664090044723054756639576948736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogUp - q11EdgeS000G029082F04LogDown) / q11EdgeS000G029082F04LogDown)) + ((q11EdgeS000G029082F04LogK : Rat) * L2.hi))) = N3.frac (4249144388467) 1099511627776 := root129_rup_cert (4249144388467 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082F04LogPositive.lo = N3.frac (4249144388403) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082F04LogPositive.hi = N3.frac (4249144388467) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249144388403 : Int) * 1099511627776 = (4249144388403 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogK : Rat) * L2.lo))) = q11EdgeS000G029082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249144388467 : Int) * 1099511627776 = (4249144388467 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082F04LogY * q11EdgeS000G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F04LogY) * q11EdgeS000G029082F04LogP6) / ((1 : Rat) - (q11EdgeS000G029082F04LogY ^ 2))))) + ((q11EdgeS000G029082F04LogUp - q11EdgeS000G029082F04LogDown) / q11EdgeS000G029082F04LogDown)) + ((q11EdgeS000G029082F04LogK : Rat) * L2.hi))) = q11EdgeS000G029082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082F04LogValue : QI := ⟨((4249144388403 : Rat) / 1099511627776), ((4249144388467 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082F04LogValue_exact : logI q11EdgeS000G029082F04LogArgument = q11EdgeS000G029082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082F04LogArgument q11EdgeS000G029082F04LogK q11EdgeS000G029082F04LogPositive q11EdgeS000G029082F04LogValue q11EdgeS000G029082F04LogK_exact q11EdgeS000G029082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04LogArgument = N3.frac (1193295530638389539062614332050031151013769081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (1193295530638389539062614332050031151013769081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193295530638389539062614332050031151013769080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F04LogPositive.lo = N3.frac (4249144388403) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082F04LogPositive.hi = N3.frac (4249144388467) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082F04LogValue.lo = N3.frac (4249144388403) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082F04LogValue.hi = N3.frac (4249144388467) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249144388403 : Int) * 1099511627776 = (4249144388403 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082F04LogPositive.lo = q11EdgeS000G029082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249144388467 : Int) * 1099511627776 = (4249144388467 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082F04LogPositive.hi = q11EdgeS000G029082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082F04AtanMagnitude : Rat := ((34543138108222655195509 : Rat) / 259114404550000000000)
def q11EdgeS000G029082F04AtanReduced : Rat := ((259114404550000000000 : Rat) / 34543138108222655195509)
def q11EdgeS000G029082F04AtanRatio : Rat := ((259114404550000000000 : Rat) / 34543138108222655195509)
def q11EdgeS000G029082F04AtanDown : Rat := ((515477379 : Rat) / 68719476736)
def q11EdgeS000G029082F04AtanUp : Rat := ((8247638065 : Rat) / 1099511627776)
def q11EdgeS000G029082F04AtanIndex : Nat := 0
theorem q11EdgeS000G029082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082F04AtanArgument = q11EdgeS000G029082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082F04AtanArgument = N3.frac (34543138108222655195509) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (34543138108222655195509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34543138108222655195509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082F04AtanMagnitude = N3.frac (34543138108222655195509) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34543138108222655195509 : Int) * 259114404550000000000 = (34543138108222655195509 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082F04AtanArgument = q11EdgeS000G029082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082F04AtanMagnitude = q11EdgeS000G029082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G029082F04AtanMagnitude = N3.frac (34543138108222655195509) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (34543138108222655195509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34284023703672655195508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (34543138108222655195509 : Int) = (259114404550000000000 : Int) * 1 * (34543138108222655195509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082F04AtanMagnitude) = N3.frac (259114404550000000000) (34543138108222655195509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082F04AtanReduced = N3.frac (259114404550000000000) (34543138108222655195509) := rfl
  have hInt14 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 34543138108222655195509 = (259114404550000000000 : Int) * 34543138108222655195509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082F04AtanMagnitude) = q11EdgeS000G029082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082F04AtanIndex_exact : atIdx q11EdgeS000G029082F04AtanReduced = q11EdgeS000G029082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G029082F04AtanReduced = N3.frac (259114404550000000000) (34543138108222655195509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34543138108222655195509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34543138108222655195508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 34543138108222655195509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32470222871822655195508 rfl
  have hBridge13 : q11EdgeS000G029082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082F04AtanIndex]
theorem q11EdgeS000G029082F04AtanRatio_exact : (q11EdgeS000G029082F04AtanReduced - (q11EdgeS000G029082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082F04AtanReduced * ((q11EdgeS000G029082F04AtanIndex : Rat) / 4)) = q11EdgeS000G029082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G029082F04AtanReduced = N3.frac (259114404550000000000) (34543138108222655195509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 34543138108222655195509) * (34543138108222655195509 : Int) = (259114404550000000000 : Int) * 34543138108222655195509 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082F04AtanReduced - ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (34543138108222655195509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34543138108222655195509 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082F04AtanReduced * ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082F04AtanReduced * ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (34543138108222655195509 : Int) = (259114404550000000000 : Int) * 34543138108222655195509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F04AtanReduced - ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F04AtanReduced * ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (34543138108222655195509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082F04AtanRatio = N3.frac (259114404550000000000) (34543138108222655195509) := rfl
  have hInt35 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34543138108222655195509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 34543138108222655195509 = (259114404550000000000 : Int) * 34543138108222655195509 := rfl
  have hBridge38 : ((q11EdgeS000G029082F04AtanReduced - ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F04AtanReduced * ((q11EdgeS000G029082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082F04AtanDown_exact : rdn q11EdgeS000G029082F04AtanRatio = q11EdgeS000G029082F04AtanDown := by
  have hBridge1 : q11EdgeS000G029082F04AtanRatio = N3.frac (259114404550000000000) (34543138108222655195509) := rfl
  have hInt2 : 0 < (34543138108222655195509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8247638064 : Int) * 34543138108222655195509 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15593358403172609745424 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((8247638064 : Int)+1) * 34543138108222655195509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18949779705050045450084 rfl
  have hBridge5 : (rdn q11EdgeS000G029082F04AtanRatio) = N3.frac (8247638064) 1099511627776 := root129_rdn_cert (8247638064 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8247638064 : Int) * 68719476736 = (515477379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082F04AtanRatio) = q11EdgeS000G029082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082F04AtanUp_exact : rup q11EdgeS000G029082F04AtanRatio = q11EdgeS000G029082F04AtanUp := by
  have hBridge1 : q11EdgeS000G029082F04AtanRatio = N3.frac (259114404550000000000) (34543138108222655195509) := rfl
  have hInt2 : 0 < (34543138108222655195509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8247638065 : Int)-1) * 34543138108222655195509 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15593358403172609745423 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (8247638065 : Int) * 34543138108222655195509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18949779705050045450085 rfl
  have hBridge5 : (rup q11EdgeS000G029082F04AtanRatio) = N3.frac (8247638065) 1099511627776 := root129_rup_cert (8247638065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F04AtanUp = N3.frac (8247638065) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8247638065 : Int) * 1099511627776 = (8247638065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082F04AtanRatio) = q11EdgeS000G029082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082F04AtanH0 : Rat := ((904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G029082F04AtanH1 : Rat := ((191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G029082F04AtanH2 : Rat := ((8108720560038262148390675942750403831314816072216439960884824352597 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G029082F04AtanH3 : Rat := ((245297462058172133207262581626797378045102135 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G029082F04AtanH4 : Rat := ((51943639859211750963887 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G029082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F04AtanP1 : Rat := ((265716928260709641 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G029082F04AtanP2 : Rat := ((70605485964307113880975212910348881 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G029082F04AtanP3 : Rat := ((18761072848790334847383937692339008555313189950261721 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G029082F04AtanP4 : Rat := ((4985134648255968858921184242482986672819610282215647694610629137952161 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G029082F04AtanP5 : Rat := ((1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G029082F04AtanP6 : Rat := ((351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G029082F04AtanH6_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 6 0 = q11EdgeS000G029082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082F04AtanH5_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 5 1 = q11EdgeS000G029082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-265716928260709641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH6)) = q11EdgeS000G029082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F04AtanDown ^ 2) 5 0 q11EdgeS000G029082F04AtanH6 q11EdgeS000G029082F04AtanH5 q11EdgeS000G029082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1311107edead50ee : q11EdgeS000G029082F04AtanH4 = N3.frac (51943639859211750963887) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanH4_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 4 2 = q11EdgeS000G029082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH4 = N3.frac (51943639859211750963887) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1311107edead50ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-265716928260709641 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-265716928260709641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH5) = N3.frac (-265716928260709641) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-265716928260709641 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51943639859211750963887 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH5)) = N3.frac (51943639859211750963887) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51943639859211750963887 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51943639859211750963887 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH5)) = q11EdgeS000G029082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F04AtanDown ^ 2) 4 1 q11EdgeS000G029082F04AtanH5 q11EdgeS000G029082F04AtanH4 q11EdgeS000G029082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_94064fece4929b75 : q11EdgeS000G029082F04AtanH3 = N3.frac (245297462058172133207262581626797378045102135) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanH3_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 3 3 = q11EdgeS000G029082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH3 = N3.frac (245297462058172133207262581626797378045102135) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_94064fece4929b75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F04AtanH4 = N3.frac (51943639859211750963887) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1311107edead50ee
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-265716928260709641 : Int) * (51943639859211750963887 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-1533589380674478518617053190656931526063 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH4) = N3.frac (-1533589380674478518617053190656931526063) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-1533589380674478518617053190656931526063 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245297462058172133207262581626797378045102135 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH4)) = N3.frac (245297462058172133207262581626797378045102135) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245297462058172133207262581626797378045102135 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245297462058172133207262581626797378045102135 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH4)) = q11EdgeS000G029082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F04AtanDown ^ 2) 3 2 q11EdgeS000G029082F04AtanH4 q11EdgeS000G029082F04AtanH3 q11EdgeS000G029082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6023127f4a48220 : q11EdgeS000G029082F04AtanH2 = N3.frac (8108720560038262148390675942750403831314816072216439960884824352597) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanH2_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 2 4 = q11EdgeS000G029082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH2 = N3.frac (8108720560038262148390675942750403831314816072216439960884824352597) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b6023127f4a48220
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F04AtanH3 = N3.frac (245297462058172133207262581626797378045102135) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_94064fece4929b75
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-265716928260709641 : Int) * (245297462058172133207262581626797378045102135 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-65179688128245469802437778443891448021254725168321139424183535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH3) = N3.frac (-65179688128245469802437778443891448021254725168321139424183535) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-65179688128245469802437778443891448021254725168321139424183535 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108720560038262148390675942750403831314816072216439960884824352597 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH3)) = N3.frac (8108720560038262148390675942750403831314816072216439960884824352597) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108720560038262148390675942750403831314816072216439960884824352597 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108720560038262148390675942750403831314816072216439960884824352597 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH3)) = q11EdgeS000G029082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F04AtanDown ^ 2) 2 3 q11EdgeS000G029082F04AtanH3 q11EdgeS000G029082F04AtanH2 q11EdgeS000G029082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a7685417f8018270 : q11EdgeS000G029082F04AtanH1 = N3.frac (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanH1_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 1 5 = q11EdgeS000G029082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH1 = N3.frac (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a7685417f8018270
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F04AtanH2 = N3.frac (8108720560038262148390675942750403831314816072216439960884824352597) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b6023127f4a48220
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-265716928260709641 : Int) * (8108720560038262148390675942750403831314816072216439960884824352597 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-2154624319337828206705944826321963029598197463061488833671333825292000261329621287677 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH2) = N3.frac (-2154624319337828206705944826321963029598197463061488833671333825292000261329621287677) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-2154624319337828206705944826321963029598197463061488833671333825292000261329621287677 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH2)) = N3.frac (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH2)) = q11EdgeS000G029082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F04AtanDown ^ 2) 1 4 q11EdgeS000G029082F04AtanH2 q11EdgeS000G029082F04AtanH1 q11EdgeS000G029082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7b6cc5b76915e61 : q11EdgeS000G029082F04AtanH0 = N3.frac (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanH0_exact : hsum (-q11EdgeS000G029082F04AtanDown ^ 2) 0 6 = q11EdgeS000G029082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge8 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (-265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F04AtanH0 = N3.frac (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a7b6cc5b76915e61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F04AtanH1 = N3.frac (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a7685417f8018270
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-265716928260709641 : Int) * (191462982144809843745202047702047057549586823464589686748077617102390530349041360716363529 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-16958318497051322721299295743591708257460327246382736262321682588800415391845911174530058034544516823694363 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH1) = N3.frac (-16958318497051322721299295743591708257460327246382736262321682588800415391845911174530058034544516823694363) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-16958318497051322721299295743591708257460327246382736262321682588800415391845911174530058034544516823694363 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH1)) = N3.frac (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F04AtanDown ^ 2)) * q11EdgeS000G029082F04AtanH1)) = q11EdgeS000G029082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F04AtanDown ^ 2) 0 5 q11EdgeS000G029082F04AtanH1 q11EdgeS000G029082F04AtanH0 q11EdgeS000G029082F04AtanH1_exact hBridge33
theorem q11EdgeS000G029082F04AtanP0_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b31d9c865918873 : q11EdgeS000G029082F04AtanP1 = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanP1_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP1 = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7b31d9c865918873
  have hBridge2 : q11EdgeS000G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge10 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (265716928260709641 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04AtanP0 * (q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265716928260709641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (265716928260709641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F04AtanP0 * (q11EdgeS000G029082F04AtanDown ^ 2)) = q11EdgeS000G029082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04AtanDown ^ 2) 0 q11EdgeS000G029082F04AtanP0 q11EdgeS000G029082F04AtanP1 q11EdgeS000G029082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c3206afe00eaa44 : q11EdgeS000G029082F04AtanP2 = N3.frac (70605485964307113880975212910348881) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanP2_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP2 = N3.frac (70605485964307113880975212910348881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1c3206afe00eaa44
  have hBridge2 : q11EdgeS000G029082F04AtanP1 = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7b31d9c865918873
  have hBridge3 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge10 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265716928260709641 : Int) * (265716928260709641 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (70605485964307113880975212910348881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04AtanP1 * (q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (70605485964307113880975212910348881) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70605485964307113880975212910348881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (70605485964307113880975212910348881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F04AtanP1 * (q11EdgeS000G029082F04AtanDown ^ 2)) = q11EdgeS000G029082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04AtanDown ^ 2) 1 q11EdgeS000G029082F04AtanP1 q11EdgeS000G029082F04AtanP2 q11EdgeS000G029082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf13ab148d1770bb : q11EdgeS000G029082F04AtanP3 = N3.frac (18761072848790334847383937692339008555313189950261721) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanP3_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP3 = N3.frac (18761072848790334847383937692339008555313189950261721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bf13ab148d1770bb
  have hBridge2 : q11EdgeS000G029082F04AtanP2 = N3.frac (70605485964307113880975212910348881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1c3206afe00eaa44
  have hBridge3 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge10 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70605485964307113880975212910348881 : Int) * (265716928260709641 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (18761072848790334847383937692339008555313189950261721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04AtanP2 * (q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (18761072848790334847383937692339008555313189950261721) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18761072848790334847383937692339008555313189950261721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (18761072848790334847383937692339008555313189950261721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F04AtanP2 * (q11EdgeS000G029082F04AtanDown ^ 2)) = q11EdgeS000G029082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04AtanDown ^ 2) 2 q11EdgeS000G029082F04AtanP2 q11EdgeS000G029082F04AtanP3 q11EdgeS000G029082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa337ae217f65702 : q11EdgeS000G029082F04AtanP4 = N3.frac (4985134648255968858921184242482986672819610282215647694610629137952161) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanP4_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP4 = N3.frac (4985134648255968858921184242482986672819610282215647694610629137952161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fa337ae217f65702
  have hBridge2 : q11EdgeS000G029082F04AtanP3 = N3.frac (18761072848790334847383937692339008555313189950261721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_bf13ab148d1770bb
  have hBridge3 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge10 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18761072848790334847383937692339008555313189950261721 : Int) * (265716928260709641 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4985134648255968858921184242482986672819610282215647694610629137952161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04AtanP3 * (q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (4985134648255968858921184242482986672819610282215647694610629137952161) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4985134648255968858921184242482986672819610282215647694610629137952161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4985134648255968858921184242482986672819610282215647694610629137952161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F04AtanP3 * (q11EdgeS000G029082F04AtanDown ^ 2)) = q11EdgeS000G029082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04AtanDown ^ 2) 3 q11EdgeS000G029082F04AtanP3 q11EdgeS000G029082F04AtanP4 q11EdgeS000G029082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8c34975de9e8cd3 : q11EdgeS000G029082F04AtanP5 = N3.frac (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanP5_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP5 = N3.frac (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c8c34975de9e8cd3
  have hBridge2 : q11EdgeS000G029082F04AtanP4 = N3.frac (4985134648255968858921184242482986672819610282215647694610629137952161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fa337ae217f65702
  have hBridge3 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge10 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4985134648255968858921184242482986672819610282215647694610629137952161 : Int) * (265716928260709641 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04AtanP4 * (q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F04AtanP4 * (q11EdgeS000G029082F04AtanDown ^ 2)) = q11EdgeS000G029082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04AtanDown ^ 2) 4 q11EdgeS000G029082F04AtanP4 q11EdgeS000G029082F04AtanP5 q11EdgeS000G029082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c1db7a124e9aa1d : q11EdgeS000G029082F04AtanP6 = N3.frac (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanP6_exact : (q11EdgeS000G029082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G029082F04AtanP6 = N3.frac (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_4c1db7a124e9aa1d
  have hBridge2 : q11EdgeS000G029082F04AtanP5 = N3.frac (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c8c34975de9e8cd3
  have hBridge3 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (515477379 : Int) * (515477379 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (265716928260709641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F04AtanDown ^ 2) = (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanDown) := pow_two q11EdgeS000G029082F04AtanDown
  have hBridge10 : (q11EdgeS000G029082F04AtanDown ^ 2) = N3.frac (265716928260709641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1324634665700609267339677388351107902119164346426139993378568725728351189221055369484201 : Int) * (265716928260709641 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F04AtanP5 * (q11EdgeS000G029082F04AtanDown ^ 2)) = N3.frac (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F04AtanP5 * (q11EdgeS000G029082F04AtanDown ^ 2)) = q11EdgeS000G029082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F04AtanDown ^ 2) 5 q11EdgeS000G029082F04AtanP5 q11EdgeS000G029082F04AtanP6 q11EdgeS000G029082F04AtanP5_exact hBridge19
def q11EdgeS000G029082F04AtanSeries : QI := ⟨((28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Rat) / (5005 * 2 ^ 468)), ((28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G029082F04AtanShifted : QI := ⟨((28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Rat) / (5005 * 2 ^ 468)), ((28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G029082F04AtanPositive : QI := ⟨((113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113 : Rat) / (95462799072265625 * 2 ^ 468)), ((113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G029082F04AtanValue : QI := ⟨((107428833925 : Rat) / 68719476736), ((859430671401 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5cc08a4b3f786db4 : q11EdgeS000G029082F04AtanSeries.lo = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efbcd6559b1ce3dc : q11EdgeS000G029082F04AtanSeries.hi = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanSeries_exact : atser q11EdgeS000G029082F04AtanRatio = q11EdgeS000G029082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082F04AtanRatio q11EdgeS000G029082F04AtanDown q11EdgeS000G029082F04AtanUp q11EdgeS000G029082F04AtanH0 q11EdgeS000G029082F04AtanP6 q11EdgeS000G029082F04AtanSeries
    q11EdgeS000G029082F04AtanDown_exact q11EdgeS000G029082F04AtanUp_exact q11EdgeS000G029082F04AtanH0_exact q11EdgeS000G029082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04AtanDown = N3.frac (515477379) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G029082F04AtanUp = N3.frac (8247638065) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082F04AtanH0 = N3.frac (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a7b6cc5b76915e61
  have hBridge7 : q11EdgeS000G029082F04AtanP6 = N3.frac (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_4c1db7a124e9aa1d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (515477379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515477379 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (515477379 : Int) * (904171936049428741414728730468151163831380321002456767486044702357311674253732404822349584320101406150471271397 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (466080179760115142071733117977720004907599525822525067064518742247982143330415761005191724347065369856659410594523228463 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanH0) = N3.frac (466080179760115142071733117977720004907599525822525067064518742247982143330415761005191724347065369856659410594523228463) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (515477379 : Int) * (351977854437617890396790663713119694120463963173232173915252213526881070083431447760991249273876397881841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) = N3.frac (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) / (13 : Rat)) = N3.frac (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((466080179760115142071733117977720004907599525822525067064518742247982143330415761005191724347065369856659410594523228463 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanH0) - ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) / (13 : Rat))) = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((466080179760115142071733117977720004907599525822525067064518742247982143330415761005191724347065369856659410594523228463 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (181436621871546789145246921342509347838498474000490243968306379152785000051322554018011187617633458750092550374739 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (28613018449977350283793287325367465600062910432075487120687944703435920894845088527436506028353491381029770448306371712219302394454870934454739 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanH0) + ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) / (13 : Rat))) = N3.frac (28613018449977350283793287325367465600062910432075487120687944703435920894845088527436506028353491381029770448306371712219302394454870934454739) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8247638065 : Int) * 68719476736 - (515477379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G029082F04AtanUp - q11EdgeS000G029082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((28613018449977350283793287325367465600062910432075487120687944703435920894845088527436506028353491381029770448306371712219302394454870934454739 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanH0) + ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F04AtanUp - q11EdgeS000G029082F04AtanDown)) = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082F04AtanSeries.lo = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5cc08a4b3f786db4
  have hBridge52 : q11EdgeS000G029082F04AtanSeries.hi = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efbcd6559b1ce3dc
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanH0) - ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) / (13 : Rat))) = q11EdgeS000G029082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanH0) + ((q11EdgeS000G029082F04AtanDown * q11EdgeS000G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F04AtanUp - q11EdgeS000G029082F04AtanDown)) = q11EdgeS000G029082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbb827e167e46978 : q11EdgeS000G029082F04AtanShifted.lo = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4626aee28eef4b3a : q11EdgeS000G029082F04AtanShifted.hi = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanShifted_exact : atanS q11EdgeS000G029082F04AtanReduced = q11EdgeS000G029082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082F04AtanReduced q11EdgeS000G029082F04AtanRatio q11EdgeS000G029082F04AtanIndex q11EdgeS000G029082F04AtanSeries q11EdgeS000G029082F04AtanShifted
    q11EdgeS000G029082F04AtanIndex_exact q11EdgeS000G029082F04AtanRatio_exact q11EdgeS000G029082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04AtanSeries.lo = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5cc08a4b3f786db4
  have hBridge5 : q11EdgeS000G029082F04AtanSeries.hi = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efbcd6559b1ce3dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082F04AtanSeries.lo) = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082F04AtanSeries.hi) = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082F04AtanShifted.lo = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fbb827e167e46978
  have hBridge17 : q11EdgeS000G029082F04AtanShifted.hi = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4626aee28eef4b3a
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082F04AtanSeries.lo) = q11EdgeS000G029082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082F04AtanSeries.hi) = q11EdgeS000G029082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f439a520dd9e5ca5 : q11EdgeS000G029082F04AtanPositive.lo = N3.frac (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8852c55105f6a5bf : q11EdgeS000G029082F04AtanPositive.hi = N3.frac (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F04AtanPositive_exact : atanP q11EdgeS000G029082F04AtanMagnitude = q11EdgeS000G029082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082F04AtanMagnitude q11EdgeS000G029082F04AtanReduced q11EdgeS000G029082F04AtanShifted q11EdgeS000G029082F04AtanPositive
    q11EdgeS000G029082F04AtanReduced_exact q11EdgeS000G029082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04AtanMagnitude = N3.frac (34543138108222655195509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (34543138108222655195509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34284023703672655195508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS000G029082F04AtanShifted.lo = N3.frac (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fbb827e167e46978
  have hBridge24 : q11EdgeS000G029082F04AtanShifted.hi = N3.frac (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4626aee28eef4b3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (28613018453446653238561956918414956347971943916000329011251935193117983470089133438828295089182259356667575095400732464934758613705874849432019 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F04AtanShifted.hi) = N3.frac (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (28613018449977350283793287185661266758971882790235357686955746867792095914467600671840594080709041341511403854437757246641539156883607145905709 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F04AtanShifted.lo) = N3.frac (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082F04AtanPositive.lo = N3.frac (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f439a520dd9e5ca5
  have hBridge46 : q11EdgeS000G029082F04AtanPositive.hi = N3.frac (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8852c55105f6a5bf
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F04AtanShifted.hi) = q11EdgeS000G029082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F04AtanShifted.lo) = q11EdgeS000G029082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082F04AtanValue_exact : atanI q11EdgeS000G029082F04AtanArgument = q11EdgeS000G029082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082F04AtanArgument q11EdgeS000G029082F04AtanMagnitude q11EdgeS000G029082F04AtanPositive q11EdgeS000G029082F04AtanValue
    q11EdgeS000G029082F04AtanMagnitude_exact q11EdgeS000G029082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04AtanArgument = N3.frac (34543138108222655195509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (34543138108222655195509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34543138108222655195509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F04AtanPositive.lo = N3.frac (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f439a520dd9e5ca5
  have hBridge10 : q11EdgeS000G029082F04AtanPositive.hi = N3.frac (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8852c55105f6a5bf
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718861342800 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43906083976639228678697647537066574264376807802907639945687103927428272767937550981978367623543261066383859119083326926759512328482944570376424389566621810688 rfl
  have hInt13 : (113739981373134168344617163320001970270176659483928873920030018756540689598735711762858659816707725163584202491038431142783056819953060157215152350773111197113 : Int) * 1099511627776 < ((1718861342800 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28850472325351021065289665632522679624422692401892897888490065010553719972213581142973356552904471846248469293703917484387301294541382495223575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G029082F04AtanPositive.lo) = N3.frac (1718861342800) 1099511627776 := root129_rdn_cert (1718861342800 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718861342802 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43906084376622629863436443279445172134718731447967484323225715997196429804203960461741833891078056830350484037003005249473610073662656423812273809290969481215 rfl
  have hInt17 : (113739981373200340047456849988931692514780538866048887666210012281225845843883875988266566396933620022801264793121898430131657370724086141072154233524463301191 : Int) * 1099511627776 ≤ (1718861342802 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28850471925367619880550869890144081754080768756833053510951452940785562935947171663209890285369676082281844375784239161673203549361670641787726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G029082F04AtanPositive.hi) = N3.frac (1718861342802) 1099511627776 := root129_rup_cert (1718861342802 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082F04AtanValue.lo = N3.frac (107428833925) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G029082F04AtanValue.hi = N3.frac (859430671401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718861342800 : Int) * 68719476736 = (107428833925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082F04AtanPositive.lo) = q11EdgeS000G029082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718861342802 : Int) * 549755813888 = (859430671401 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082F04AtanPositive.hi) = q11EdgeS000G029082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082F04 : EV := ⟨⟨((1791791909109 : Rat) / 274877906944), ((3583583818329 : Rat) / 549755813888)⟩, ⟨((4249144388403 : Rat) / 2199023255552), ((4249144388467 : Rat) / 2199023255552)⟩, ⟨((107428833925 : Rat) / 68719476736), ((859430671401 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G029082F04AtU_exact : edge q11EdgeS000G029082F04U q11EdgeS000G029082Y = q11EdgeS000G029082F04 := by
  refine q11Edge082_exact q11EdgeS000G029082F04U q11EdgeS000G029082Y q11EdgeS000G029082F04LogArgument q11EdgeS000G029082F04AtanArgument q11EdgeS000G029082F04LogValue q11EdgeS000G029082F04AtanValue q11EdgeS000G029082F04
    q11EdgeS000G029082F04LogArgument_exact q11EdgeS000G029082F04AtanArgument_exact q11EdgeS000G029082F04LogValue_exact q11EdgeS000G029082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F04U = N3.frac (34543138108222655195509) (5002560602377731205000) := rfl
  have hBridge5 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (5002560602377731205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002560602377731204999 rfl
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (34543138108222655195509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34543138108222655195509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082F04LogValue.lo = N3.frac (4249144388403) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082F04LogValue.hi = N3.frac (4249144388467) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249144388403 : Int) * (2199023255552 : Int) = (4249144388403 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) = N3.frac (4249144388403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249144388467 : Int) * (2199023255552 : Int) = (4249144388467 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) = N3.frac (4249144388467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082F04AtanValue.lo = N3.frac (107428833925) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G029082F04AtanValue.hi = N3.frac (859430671401) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249144388403 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050121132851 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050121132851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34543138108222655195509 : Int) * (2050121132851 : Int) * (11000747101936852666446679900160000 : Int) = (70817617430657978907560071967566159 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) - (1 : Rat))) = N3.frac (70817617430657978907560071967566159) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537145854586760384103841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (107428833925 : Int) * (537145854586760384103841792 : Int) = (43494309896839397435546875 : Int) * 1000512120475546241 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.lo) = N3.frac (43494309896839397435546875) (537145854586760384103841792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537145854586760384103841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70817617430657978907560071967566159 : Int) * 537145854586760384103841792 + (43494309896839397435546875 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (71708380897345249767040071967566159 : Int) * 11000747101936852666446679900160000 * 537145854586760384103841792 := rfl
  have hBridge57 : ((q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.lo)) = N3.frac (71708380897345249767040071967566159) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249144388467 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050121132915 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050121132915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2200149420387370533289335980032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34543138108222655195509 : Int) * (2050121132915 : Int) * (2200149420387370533289335980032000 : Int) = (14163523486573747949297264380015747 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) - (1 : Rat))) = N3.frac (14163523486573747949297264380015747) (2200149420387370533289335980032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (859430671401 : Int) * (4297166836694083072830734336 : Int) = (347954479175120045741484375 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.hi) = N3.frac (347954479175120045741484375) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2200149420387370533289335980032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2200149420387370533289335980032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14163523486573747949297264380015747 : Int) * 4297166836694083072830734336 + (347954479175120045741484375 : Int) * 2200149420387370533289335980032000) * (2200149420387370533289335980032000 : Int) = (14341676179911409412716904380015747 : Int) * 2200149420387370533289335980032000 * 4297166836694083072830734336 := rfl
  have hBridge77 : ((q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.hi)) = N3.frac (14341676179911409412716904380015747) (2200149420387370533289335980032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7167167636436 : Int) * 11000747101936852666446679900160000 ≤ (71708380897345249767040071967566159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570045318099259829638900832272384 rfl
  have hInt80 : (71708380897345249767040071967566159 : Int) * 1099511627776 < ((7167167636436 : Int)+1) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8430701783837592836807779067887615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.lo))) = N3.frac (7167167636436) 1099511627776 := root129_rdn_cert (7167167636436 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2200149420387370533289335980032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7167167636658 : Int)-1) * 2200149420387370533289335980032000 < (14341676179911409412716904380015747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660356324839829156071685249564671 rfl
  have hInt84 : (14341676179911409412716904380015747 : Int) * 1099511627776 ≤ (7167167636658 : Int) * 2200149420387370533289335980032000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539793095547541377217650730467328 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.hi))) = N3.frac (7167167636658) 1099511627776 := root129_rup_cert (7167167636658 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082F04.g.lo = N3.frac (1791791909109) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7167167636436 : Int) * 274877906944 = (1791791909109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.lo))) = q11EdgeS000G029082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082F04.g.hi = N3.frac (3583583818329) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7167167636658 : Int) * 549755813888 = (3583583818329 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F04AtanValue.hi))) = q11EdgeS000G029082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082F04.l.lo = N3.frac (4249144388403) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249144388403 : Int) * 2199023255552 = (4249144388403 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.lo) = q11EdgeS000G029082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082F04.l.hi = N3.frac (4249144388467) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249144388467 : Int) * 2199023255552 = (4249144388467 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F04LogValue.hi) = q11EdgeS000G029082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082F04.a.lo = N3.frac (107428833925) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107428833925 : Int) * 68719476736 = (107428833925 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G029082F04AtanValue.lo = q11EdgeS000G029082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082F04.a.hi = N3.frac (859430671401) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859430671401 : Int) * 549755813888 = (859430671401 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G029082F04AtanValue.hi = q11EdgeS000G029082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082F04_exact : edge (q11EdgeS000G029082X + frequencyEdge 4) q11EdgeS000G029082Y = q11EdgeS000G029082F04 := by
  rw [q11EdgeS000G029082F04U_exact]
  exact q11EdgeS000G029082F04AtU_exact

end Li2Lean.P0.Q11Data
end
