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
def q11EdgeS000G029082F02U : Rat := ((24538016903467192785509 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082F02LogArgument : Rat := ((602181413829486981405479760016085658480389081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082F02AtanArgument : Rat := ((24538016903467192785509 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082F02U_exact : q11EdgeS000G029082X + frequencyEdge 2 = q11EdgeS000G029082F02U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 2 + (5 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (24538016903467192785509 : Int) * 5002560602377731205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G029082X + frequencyEdge 2) = N3.frac (24538016903467192785509) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082F02U = N3.frac (24538016903467192785509) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24538016903467192785509 : Int) * 5002560602377731205000 = (24538016903467192785509 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X + frequencyEdge 2) = q11EdgeS000G029082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082F02LogArgument_exact : q11EdgeS000G029082F02U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082F02LogArgument := by
  have hBridge1 : q11EdgeS000G029082F02U = N3.frac (24538016903467192785509) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24538016903467192785509 : Int) * (24538016903467192785509 : Int) * (25025612580461848892700651683230752025000000 : Int) = (602114273554841680344777260016085658480389081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082F02U * q11EdgeS000G029082F02U) = N3.frac (602114273554841680344777260016085658480389081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02U ^ 2) = (q11EdgeS000G029082F02U * q11EdgeS000G029082F02U) := pow_two q11EdgeS000G029082F02U
  have hBridge8 : (q11EdgeS000G029082F02U ^ 2) = N3.frac (602114273554841680344777260016085658480389081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602114273554841680344777260016085658480389081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (602181413829486981405479760016085658480389081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082F02U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (602181413829486981405479760016085658480389081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082F02LogArgument = N3.frac (602181413829486981405479760016085658480389081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602181413829486981405479760016085658480389081 : Int) * 25025612580461848892700651683230752025000000 = (602181413829486981405479760016085658480389081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082F02U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082F02AtanArgument_exact : q11EdgeS000G029082F02U / q11EdgeS000G029082Y = q11EdgeS000G029082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G029082F02U = N3.frac (24538016903467192785509) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24538016903467192785509 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (24538016903467192785509 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082F02U / q11EdgeS000G029082Y) = N3.frac (24538016903467192785509) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082F02AtanArgument = N3.frac (24538016903467192785509) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24538016903467192785509 : Int) * 259114404550000000000 = (24538016903467192785509 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082F02U / q11EdgeS000G029082Y) = q11EdgeS000G029082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082F02LogK : Int := 5
def q11EdgeS000G029082F02LogDown : Rat := ((206696197373 : Rat) / 274877906944)
def q11EdgeS000G029082F02LogUp : Rat := ((826784789493 : Rat) / 1099511627776)
def q11EdgeS000G029082F02LogY : Rat := ((-68181709571 : Rat) / 481574104317)
theorem q11EdgeS000G029082F02LogK_exact : logRed q11EdgeS000G029082F02LogArgument = q11EdgeS000G029082F02LogK := by
  have hBridge1 : q11EdgeS000G029082F02LogArgument = N3.frac (602181413829486981405479760016085658480389081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8168134144795209123540958714416640646294679 : Int) * 602181413829486981405479760016085658480389081 + (196546580102572327951427156065489449544695076 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082F02LogArgument.num = (602181413829486981405479760016085658480389081 : Int) ∧ q11EdgeS000G029082F02LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-8168134144795209123540958714416640646294679) (196546580102572327951427156065489449544695076) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602181413829486981405479760016085658480389081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602181413829486981405479760016085658480389081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602181413829486981405479760016085658480389081 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400409801287389582283210426931692032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602181413829486981405479760016085658480389081 : Int) * 1 * (400409801287389582283210426931692032400000000 : Int) = (602181413829486981405479760016085658480389081 : Int) * 25025612580461848892700651683230752025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082F02LogArgument / pow2z (4 : Int)) = N3.frac (602181413829486981405479760016085658480389081) (400409801287389582283210426931692032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400409801287389582283210426931692032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400409801287389582283210426931692032399999999 rfl
  have hInt41 : (4 : Int) * 400409801287389582283210426931692032400000000 < (602181413829486981405479760016085658480389081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204905036338902615083597572321488845841167242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G029082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602181413829486981405479760016085658480389081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G029082F02LogDown_exact : rdn (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK) = q11EdgeS000G029082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogArgument = N3.frac (602181413829486981405479760016085658480389081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800819602574779164566420853863384064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602181413829486981405479760016085658480389081 : Int) * 1 * (800819602574779164566420853863384064800000000 : Int) = (602181413829486981405479760016085658480389081 : Int) * 25025612580461848892700651683230752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK) = N3.frac (602181413829486981405479760016085658480389081) (800819602574779164566420853863384064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800819602574779164566420853863384064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826784789492 : Int) * 800819602574779164566420853863384064800000000 ≤ (602181413829486981405479760016085658480389081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 256415867703804108191293357206129942526713856 rfl
  have hInt18 : (602181413829486981405479760016085658480389081 : Int) * 1099511627776 < ((826784789492 : Int)+1) * 800819602574779164566420853863384064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544403734870975056375127496657254122273286143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK)) = N3.frac (826784789492) 1099511627776 := root129_rdn_cert (826784789492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F02LogDown = N3.frac (206696197373) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826784789492 : Int) * 274877906944 = (206696197373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK)) = q11EdgeS000G029082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F02LogUp_exact : rup (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK) = q11EdgeS000G029082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogArgument = N3.frac (602181413829486981405479760016085658480389081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800819602574779164566420853863384064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602181413829486981405479760016085658480389081 : Int) * 1 * (800819602574779164566420853863384064800000000 : Int) = (602181413829486981405479760016085658480389081 : Int) * 25025612580461848892700651683230752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK) = N3.frac (602181413829486981405479760016085658480389081) (800819602574779164566420853863384064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800819602574779164566420853863384064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826784789493 : Int)-1) * 800819602574779164566420853863384064800000000 < (602181413829486981405479760016085658480389081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256415867703804108191293357206129942526713855 rfl
  have hInt18 : (602181413829486981405479760016085658480389081 : Int) * 1099511627776 ≤ (826784789493 : Int) * 800819602574779164566420853863384064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544403734870975056375127496657254122273286144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK)) = N3.frac (826784789493) 1099511627776 := root129_rup_cert (826784789493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F02LogUp = N3.frac (826784789493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826784789493 : Int) * 1099511627776 = (826784789493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082F02LogArgument / pow2z q11EdgeS000G029082F02LogK)) = q11EdgeS000G029082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F02LogY_exact : logCoordinate q11EdgeS000G029082F02LogDown = q11EdgeS000G029082F02LogY := by
  have hBridge1 : q11EdgeS000G029082F02LogDown = N3.frac (206696197373) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206696197373 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68181709571 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082F02LogDown - (1 : Rat)) = N3.frac (-68181709571) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206696197373 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481574104317 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082F02LogDown + (1 : Rat)) = N3.frac (481574104317) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68181709571 : Int) * 274877906944 * (481574104317 : Int) = (-68181709571 : Int) * 274877906944 * (481574104317 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082F02LogDown - (1 : Rat)) / (q11EdgeS000G029082F02LogDown + (1 : Rat))) = N3.frac (-68181709571) (481574104317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082F02LogDown = ((q11EdgeS000G029082F02LogDown - (1 : Rat)) / (q11EdgeS000G029082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082F02LogDown = N3.frac (-68181709571) (481574104317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt23 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68181709571 : Int) * 481574104317 = (-68181709571 : Int) * 481574104317 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082F02LogDown = q11EdgeS000G029082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082F02LogH0 : Rat := ((260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588 : Rat) / 258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865)
def q11EdgeS000G029082F02LogH1 : Rat := ((375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603 : Rat) / 1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785)
def q11EdgeS000G029082F02LogH2 : Rat := ((974407758201147704215334180489932862345643859201403203654596368342619488 : Rat) / 4802191590436620049501666689395350229063699104476007642563945076479295065)
def q11EdgeS000G029082F02LogH3 : Rat := ((600998271626234104848587415219998838213722760295 : Rat) / 4141362316635022978853852695768228380628709428317)
def q11EdgeS000G029082F02LogH4 : Rat := ((288098723012905168381972 : Rat) / 2551049797435928778401379)
def q11EdgeS000G029082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F02LogP1 : Rat := ((4648745520024193004041 : Rat) / 231913617948720798036489)
def q11EdgeS000G029082F02LogP2 : Rat := ((21610834909945004638302466594084527842329681 : Rat) / 53783926190065233491608476568418550397775447121)
def q11EdgeS000G029082F02LogP3 : Rat := ((100463271971589274774993495352502322626036325400564178983287240921 : Rat) / 12473224910224987141562770621806104491074543128509110759906350847998169)
def q11EdgeS000G029082F02LogP4 : Rat := ((467028185504897716735080760910909670096192806473888515073263356230481939411065493561761 : Rat) / 2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641)
def q11EdgeS000G029082F02LogP5 : Rat := ((2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201 : Rat) / 670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449)
def q11EdgeS000G029082F02LogP6 : Rat := ((10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241 : Rat) / 155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561)
theorem q11EdgeS000G029082F02LogH6_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 6 0 = q11EdgeS000G029082F02LogH6 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082F02LogH5_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 5 1 = q11EdgeS000G029082F02LogH5 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4648745520024193004041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231913617948720798036489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH6)) = q11EdgeS000G029082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 5 0 q11EdgeS000G029082F02LogH6 q11EdgeS000G029082F02LogH5 q11EdgeS000G029082F02LogH6_exact hBridge32
theorem q11EdgeS000G029082F02LogH4_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 4 2 = q11EdgeS000G029082F02LogH4 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH4 = N3.frac (288098723012905168381972) (2551049797435928778401379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2551049797435928778401379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4648745520024193004041 : Int) * (1 : Int) * (2551049797435928778401379 : Int) = (4648745520024193004041 : Int) * 231913617948720798036489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH5) = N3.frac (4648745520024193004041) (2551049797435928778401379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2551049797435928778401379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2551049797435928778401379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2551049797435928778401379 + (4648745520024193004041 : Int) * 9) * (2551049797435928778401379 : Int) = (288098723012905168381972 : Int) * 9 * 2551049797435928778401379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH5)) = N3.frac (288098723012905168381972) (2551049797435928778401379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2551049797435928778401379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2551049797435928778401379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288098723012905168381972 : Int) * 2551049797435928778401379 = (288098723012905168381972 : Int) * 2551049797435928778401379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH5)) = q11EdgeS000G029082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 4 1 q11EdgeS000G029082F02LogH5 q11EdgeS000G029082F02LogH4 q11EdgeS000G029082F02LogH5_exact hBridge32
theorem q11EdgeS000G029082F02LogH3_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 3 3 = q11EdgeS000G029082F02LogH3 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH3 = N3.frac (600998271626234104848587415219998838213722760295) (4141362316635022978853852695768228380628709428317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F02LogH4 = N3.frac (288098723012905168381972) (2551049797435928778401379) := rfl
  have hInt19 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2551049797435928778401379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (591623188090717568407693242252604054375529918331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4648745520024193004041 : Int) * (288098723012905168381972 : Int) * (591623188090717568407693242252604054375529918331 : Int) = (1339297647930933777270596138199254834027548852 : Int) * 231913617948720798036489 * 2551049797435928778401379 := rfl
  have hBridge23 : ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH4) = N3.frac (1339297647930933777270596138199254834027548852) (591623188090717568407693242252604054375529918331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591623188090717568407693242252604054375529918331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4141362316635022978853852695768228380628709428317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 591623188090717568407693242252604054375529918331 + (1339297647930933777270596138199254834027548852 : Int) * 7) * (4141362316635022978853852695768228380628709428317 : Int) = (600998271626234104848587415219998838213722760295 : Int) * 7 * 591623188090717568407693242252604054375529918331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH4)) = N3.frac (600998271626234104848587415219998838213722760295) (4141362316635022978853852695768228380628709428317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4141362316635022978853852695768228380628709428317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4141362316635022978853852695768228380628709428317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (600998271626234104848587415219998838213722760295 : Int) * 4141362316635022978853852695768228380628709428317 = (600998271626234104848587415219998838213722760295 : Int) * 4141362316635022978853852695768228380628709428317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH4)) = q11EdgeS000G029082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 3 2 q11EdgeS000G029082F02LogH4 q11EdgeS000G029082F02LogH3 q11EdgeS000G029082F02LogH4_exact hBridge32
theorem q11EdgeS000G029082F02LogH2_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 2 4 = q11EdgeS000G029082F02LogH2 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH2 = N3.frac (974407758201147704215334180489932862345643859201403203654596368342619488) (4802191590436620049501666689395350229063699104476007642563945076479295065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F02LogH3 = N3.frac (600998271626234104848587415219998838213722760295) (4141362316635022978853852695768228380628709428317) := rfl
  have hInt19 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4141362316635022978853852695768228380628709428317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (960438318087324009900333337879070045812739820895201528512789015295859013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4648745520024193004041 : Int) * (600998271626234104848587415219998838213722760295 : Int) * (960438318087324009900333337879070045812739820895201528512789015295859013 : Int) = (2793888022764738863000168522172563306580807661240335028361470609352095 : Int) * 231913617948720798036489 * 4141362316635022978853852695768228380628709428317 := rfl
  have hBridge23 : ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH3) = N3.frac (2793888022764738863000168522172563306580807661240335028361470609352095) (960438318087324009900333337879070045812739820895201528512789015295859013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (960438318087324009900333337879070045812739820895201528512789015295859013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4802191590436620049501666689395350229063699104476007642563945076479295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 960438318087324009900333337879070045812739820895201528512789015295859013 + (2793888022764738863000168522172563306580807661240335028361470609352095 : Int) * 5) * (4802191590436620049501666689395350229063699104476007642563945076479295065 : Int) = (974407758201147704215334180489932862345643859201403203654596368342619488 : Int) * 5 * 960438318087324009900333337879070045812739820895201528512789015295859013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH3)) = N3.frac (974407758201147704215334180489932862345643859201403203654596368342619488) (4802191590436620049501666689395350229063699104476007642563945076479295065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4802191590436620049501666689395350229063699104476007642563945076479295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4802191590436620049501666689395350229063699104476007642563945076479295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (974407758201147704215334180489932862345643859201403203654596368342619488 : Int) * 4802191590436620049501666689395350229063699104476007642563945076479295065 = (974407758201147704215334180489932862345643859201403203654596368342619488 : Int) * 4802191590436620049501666689395350229063699104476007642563945076479295065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH3)) = q11EdgeS000G029082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 2 3 q11EdgeS000G029082F02LogH3 q11EdgeS000G029082F02LogH2 q11EdgeS000G029082F02LogH3_exact hBridge32
theorem q11EdgeS000G029082F02LogH1_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 1 5 = q11EdgeS000G029082F02LogH1 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH1 = N3.frac (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603) (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F02LogH2 = N3.frac (974407758201147704215334180489932862345643859201403203654596368342619488) (4802191590436620049501666689395350229063699104476007642563945076479295065) := rfl
  have hInt19 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4802191590436620049501666689395350229063699104476007642563945076479295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4648745520024193004041 : Int) * (974407758201147704215334180489932862345643859201403203654596368342619488 : Int) * (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) = (4529773700614402499661062004154366251492846951076580779327358877479908165812230677745709351008 : Int) * 231913617948720798036489 * 4802191590436620049501666689395350229063699104476007642563945076479295065 := rfl
  have hBridge23 : ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH2) = N3.frac (4529773700614402499661062004154366251492846951076580779327358877479908165812230677745709351008) (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 + (4529773700614402499661062004154366251492846951076580779327358877479908165812230677745709351008 : Int) * 3) * (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) = (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603 : Int) * 3 * 1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH2)) = N3.frac (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603) (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603 : Int) * 1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 = (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603 : Int) * 1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH2)) = q11EdgeS000G029082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 1 4 q11EdgeS000G029082F02LogH2 q11EdgeS000G029082F02LogH1 q11EdgeS000G029082F02LogH2_exact hBridge32
theorem q11EdgeS000G029082F02LogH0_exact : hsum (q11EdgeS000G029082F02LogY ^ 2) 0 6 = q11EdgeS000G029082F02LogH0 := by
  have hBridge1 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt2 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge6 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge8 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F02LogH0 = N3.frac (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588) (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F02LogH1 = N3.frac (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603) (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785) := rfl
  have hInt19 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4648745520024193004041 : Int) * (375760982307640470145593422069338955412620215402687968727766130746228150162320144491050665226603 : Int) * (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) = (1746817183102533684323440043985716079854364513745176930274738420383955297595019476490909426126798173700722944559702723 : Int) * 231913617948720798036489 * 1113693625821078202937797080195553767483382105354834163845316315606244725989523741439914867626785 := rfl
  have hBridge23 : ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH1) = N3.frac (1746817183102533684323440043985716079854364513745176930274738420383955297595019476490909426126798173700722944559702723) (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 + (1746817183102533684323440043985716079854364513745176930274738420383955297595019476490909426126798173700722944559702723 : Int) * 1) * (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) = (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588 : Int) * 1 * 258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH1)) = N3.frac (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588) (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588 : Int) * 258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 = (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588 : Int) * 258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F02LogY ^ 2) * q11EdgeS000G029082F02LogH1)) = q11EdgeS000G029082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 0 5 q11EdgeS000G029082F02LogH1 q11EdgeS000G029082F02LogH0 q11EdgeS000G029082F02LogH1_exact hBridge32
theorem q11EdgeS000G029082F02LogP0_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F02LogP0 := by
  have hBridge1 : q11EdgeS000G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082F02LogP1_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F02LogP1 := by
  have hBridge1 : q11EdgeS000G029082F02LogP1 = N3.frac (4648745520024193004041) (231913617948720798036489) := rfl
  have hBridge2 : q11EdgeS000G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt4 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge8 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge10 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4648745520024193004041 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 1 * 231913617948720798036489 := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogP0 * (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4648745520024193004041 : Int) * 231913617948720798036489 = (4648745520024193004041 : Int) * 231913617948720798036489 := rfl
  have hBridge19 : (q11EdgeS000G029082F02LogP0 * (q11EdgeS000G029082F02LogY ^ 2)) = q11EdgeS000G029082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 0 q11EdgeS000G029082F02LogP0 q11EdgeS000G029082F02LogP1 q11EdgeS000G029082F02LogP0_exact hBridge19
theorem q11EdgeS000G029082F02LogP2_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F02LogP2 := by
  have hBridge1 : q11EdgeS000G029082F02LogP2 = N3.frac (21610834909945004638302466594084527842329681) (53783926190065233491608476568418550397775447121) := rfl
  have hBridge2 : q11EdgeS000G029082F02LogP1 = N3.frac (4648745520024193004041) (231913617948720798036489) := rfl
  have hBridge3 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt4 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge8 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge10 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge9.trans hBridge8
  have hInt11 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53783926190065233491608476568418550397775447121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4648745520024193004041 : Int) * (4648745520024193004041 : Int) * (53783926190065233491608476568418550397775447121 : Int) = (21610834909945004638302466594084527842329681 : Int) * 231913617948720798036489 * 231913617948720798036489 := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogP1 * (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (21610834909945004638302466594084527842329681) (53783926190065233491608476568418550397775447121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53783926190065233491608476568418550397775447121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53783926190065233491608476568418550397775447121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21610834909945004638302466594084527842329681 : Int) * 53783926190065233491608476568418550397775447121 = (21610834909945004638302466594084527842329681 : Int) * 53783926190065233491608476568418550397775447121 := rfl
  have hBridge19 : (q11EdgeS000G029082F02LogP1 * (q11EdgeS000G029082F02LogY ^ 2)) = q11EdgeS000G029082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 1 q11EdgeS000G029082F02LogP1 q11EdgeS000G029082F02LogP2 q11EdgeS000G029082F02LogP1_exact hBridge19
theorem q11EdgeS000G029082F02LogP3_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F02LogP3 := by
  have hBridge1 : q11EdgeS000G029082F02LogP3 = N3.frac (100463271971589274774993495352502322626036325400564178983287240921) (12473224910224987141562770621806104491074543128509110759906350847998169) := rfl
  have hBridge2 : q11EdgeS000G029082F02LogP2 = N3.frac (21610834909945004638302466594084527842329681) (53783926190065233491608476568418550397775447121) := rfl
  have hBridge3 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt4 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge8 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge10 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge9.trans hBridge8
  have hInt11 : (53783926190065233491608476568418550397775447121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12473224910224987141562770621806104491074543128509110759906350847998169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21610834909945004638302466594084527842329681 : Int) * (4648745520024193004041 : Int) * (12473224910224987141562770621806104491074543128509110759906350847998169 : Int) = (100463271971589274774993495352502322626036325400564178983287240921 : Int) * 53783926190065233491608476568418550397775447121 * 231913617948720798036489 := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogP2 * (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (100463271971589274774993495352502322626036325400564178983287240921) (12473224910224987141562770621806104491074543128509110759906350847998169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12473224910224987141562770621806104491074543128509110759906350847998169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12473224910224987141562770621806104491074543128509110759906350847998169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100463271971589274774993495352502322626036325400564178983287240921 : Int) * 12473224910224987141562770621806104491074543128509110759906350847998169 = (100463271971589274774993495352502322626036325400564178983287240921 : Int) * 12473224910224987141562770621806104491074543128509110759906350847998169 := rfl
  have hBridge19 : (q11EdgeS000G029082F02LogP2 * (q11EdgeS000G029082F02LogY ^ 2)) = q11EdgeS000G029082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 2 q11EdgeS000G029082F02LogP2 q11EdgeS000G029082F02LogP3 q11EdgeS000G029082F02LogP2_exact hBridge19
theorem q11EdgeS000G029082F02LogP4_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F02LogP4 := by
  have hBridge1 : q11EdgeS000G029082F02LogP4 = N3.frac (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761) (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641) := rfl
  have hBridge2 : q11EdgeS000G029082F02LogP3 = N3.frac (100463271971589274774993495352502322626036325400564178983287240921) (12473224910224987141562770621806104491074543128509110759906350847998169) := rfl
  have hBridge3 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt4 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge8 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge10 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge9.trans hBridge8
  have hInt11 : (12473224910224987141562770621806104491074543128509110759906350847998169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100463271971589274774993495352502322626036325400564178983287240921 : Int) * (4648745520024193004041 : Int) * (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 : Int) = (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761 : Int) * 12473224910224987141562770621806104491074543128509110759906350847998169 * 231913617948720798036489 := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogP3 * (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761) (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761 : Int) * 2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 = (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761 : Int) * 2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 := rfl
  have hBridge19 : (q11EdgeS000G029082F02LogP3 * (q11EdgeS000G029082F02LogY ^ 2)) = q11EdgeS000G029082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 3 q11EdgeS000G029082F02LogP3 q11EdgeS000G029082F02LogP4 q11EdgeS000G029082F02LogP3_exact hBridge19
theorem q11EdgeS000G029082F02LogP5_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F02LogP5 := by
  have hBridge1 : q11EdgeS000G029082F02LogP5 = N3.frac (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201) (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449) := rfl
  have hBridge2 : q11EdgeS000G029082F02LogP4 = N3.frac (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761) (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641) := rfl
  have hBridge3 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt4 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge8 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge10 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge9.trans hBridge8
  have hInt11 : (2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467028185504897716735080760910909670096192806473888515073263356230481939411065493561761 : Int) * (4648745520024193004041 : Int) * (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 : Int) = (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201 : Int) * 2892710716418384942695576831676763032424369104817751074922899521055181106466295432311467188641 * 231913617948720798036489 := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogP4 * (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201) (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201 : Int) * 670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 = (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201 : Int) * 670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 := rfl
  have hBridge19 : (q11EdgeS000G029082F02LogP4 * (q11EdgeS000G029082F02LogY ^ 2)) = q11EdgeS000G029082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 4 q11EdgeS000G029082F02LogP4 q11EdgeS000G029082F02LogP5 q11EdgeS000G029082F02LogP4_exact hBridge19
theorem q11EdgeS000G029082F02LogP6_exact : (q11EdgeS000G029082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F02LogP6 := by
  have hBridge1 : q11EdgeS000G029082F02LogP6 = N3.frac (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241) (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561) := rfl
  have hBridge2 : q11EdgeS000G029082F02LogP5 = N3.frac (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201) (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449) := rfl
  have hBridge3 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hInt4 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge8 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge10 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge9.trans hBridge8
  have hInt11 : (670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2171095185090921013509616602209045930159533270641339400852023414862767953066443423709374716706575343356076201 : Int) * (4648745520024193004041 : Int) * (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 : Int) = (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241 : Int) * 670859007923623756728022938972280660694132923230937515650382872687380648052811564282940292334694414284919181764321449 * 231913617948720798036489 := rfl
  have hBridge15 : (q11EdgeS000G029082F02LogP5 * (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241) (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241 : Int) * 155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 = (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241 : Int) * 155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 := rfl
  have hBridge19 : (q11EdgeS000G029082F02LogP5 * (q11EdgeS000G029082F02LogY ^ 2)) = q11EdgeS000G029082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02LogY ^ 2) 5 q11EdgeS000G029082F02LogP5 q11EdgeS000G029082F02LogP6 q11EdgeS000G029082F02LogP5_exact hBridge19
def q11EdgeS000G029082F02LogPositive : QI := ⟨((3497171497457 : Rat) / 1099511627776), ((874292874375 : Rat) / 274877906944)⟩
theorem q11EdgeS000G029082F02LogPositive_exact : logPos q11EdgeS000G029082F02LogArgument q11EdgeS000G029082F02LogK = q11EdgeS000G029082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082F02LogArgument q11EdgeS000G029082F02LogK q11EdgeS000G029082F02LogDown q11EdgeS000G029082F02LogUp q11EdgeS000G029082F02LogY q11EdgeS000G029082F02LogH0 q11EdgeS000G029082F02LogP6 q11EdgeS000G029082F02LogPositive
    q11EdgeS000G029082F02LogDown_exact q11EdgeS000G029082F02LogUp_exact q11EdgeS000G029082F02LogY_exact q11EdgeS000G029082F02LogH0_exact q11EdgeS000G029082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02LogDown = N3.frac (206696197373) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G029082F02LogUp = N3.frac (826784789493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082F02LogY = N3.frac (-68181709571) (481574104317) := rfl
  have hBridge7 : q11EdgeS000G029082F02LogH0 = N3.frac (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588) (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865) := rfl
  have hBridge8 : q11EdgeS000G029082F02LogP6 = N3.frac (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241) (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206696197373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206696197372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481574104317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481574104316 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68181709571 : Int) * 1 < (0 : Int) * 481574104317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68181709570 rfl
  have hBridge16 : q11EdgeS000G029082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082F02LogY) = N3.frac (68181709571) (481574104317) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68181709571) (481574104317))
  have hInt18 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68181709571 : Int) * (260027535233697680024612271548313770447095539957656120455672144405025504797927471725422921974984147673394607923823460588 : Int) * (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) = (-17729121887766944831854602030589715991403830925882335242799230329418221560979957919905099923244562883996366521139546481687180887748 : Int) * 481574104317 * 258280718050595146340288831504328054367241175443910943525397405984641549500332452248932012548857349499693884979263757865 := rfl
  have hBridge22 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0) = N3.frac (-17729121887766944831854602030589715991403830925882335242799230329418221560979957919905099923244562883996366521139546481687180887748) (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17729121887766944831854602030589715991403830925882335242799230329418221560979957919905099923244562883996366521139546481687180887748 : Int) * (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) = (-35458243775533889663709204061179431982807661851764670485598460658836443121959915839810199846489125767992733042279092963374361775496 : Int) * 1 * 124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) = N3.frac (-35458243775533889663709204061179431982807661851764670485598460658836443121959915839810199846489125767992733042279092963374361775496) (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74923944295712539856406986422772737345508869498896052028201138364590223411758460916308324569262784745489512655893355617615515487801489209884152551105837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68181709571 : Int) * (10092869015237515168812989951469174341352967314899978258701627903564859457936000692851399260382260059699886411670454034032696928241 : Int) * (74923944295712539856406986422772737345508869498896052028201138364590223411758460916308324569262784745489512655893355617615515487801489209884152551105837 : Int) = (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * 481574104317 * 155581339661057138537191512910924769644062334219134615429270393811523363335802530484195060467314809305756852129176018760067542047194627352561 := rfl
  have hBridge32 : ((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) = N3.frac (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611) (74923944295712539856406986422772737345508869498896052028201138364590223411758460916308324569262784745489512655893355617615515487801489209884152551105837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481574104317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68181709571 : Int) * (-68181709571 : Int) * (231913617948720798036489 : Int) = (4648745520024193004041 : Int) * 481574104317 * 481574104317 := rfl
  have hBridge37 : (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) = N3.frac (4648745520024193004041) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082F02LogY ^ 2) = (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogY) := pow_two q11EdgeS000G029082F02LogY
  have hBridge39 : (q11EdgeS000G029082F02LogY ^ 2) = N3.frac (4648745520024193004041) (231913617948720798036489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231913617948720798036489 - (4648745520024193004041 : Int) * 1) * (231913617948720798036489 : Int) = (227264872428696605032448 : Int) * 1 * 231913617948720798036489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2)) = N3.frac (227264872428696605032448) (231913617948720798036489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74923944295712539856406986422772737345508869498896052028201138364590223411758460916308324569262784745489512655893355617615515487801489209884152551105837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231913617948720798036489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73422081863191435523710719859226518605316061422185452208199390734302353363686786966672748736931353061768318172115332231472661090344342273400307590365184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227264872428696605032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * 231913617948720798036489 * (73422081863191435523710719859226518605316061422185452208199390734302353363686786966672748736931353061768318172115332231472661090344342273400307590365184 : Int) = (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * 74923944295712539856406986422772737345508869498896052028201138364590223411758460916308324569262784745489512655893355617615515487801489209884152551105837 * (227264872428696605032448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))) = N3.frac (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611) (73422081863191435523710719859226518605316061422185452208199390734302353363686786966672748736931353061768318172115332231472661090344342273400307590365184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73422081863191435523710719859226518605316061422185452208199390734302353363686786966672748736931353061768318172115332231472661090344342273400307590365184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * (36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 : Int) = (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * 1 * 73422081863191435523710719859226518605316061422185452208199390734302353363686786966672748736931353061768318172115332231472661090344342273400307590365184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2)))) = N3.frac (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611) (36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G029082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G029082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826784789493 : Int) * 274877906944 - (206696197373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G029082F02LogUp - q11EdgeS000G029082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826784789492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206696197373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (826784789492 : Int) = (1 : Int) * 1099511627776 * (206696197373 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082F02LogUp - q11EdgeS000G029082F02LogDown) / q11EdgeS000G029082F02LogDown) = N3.frac (1) (826784789492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14133750758664351338314313572901104831523341823770699550078382716353203022509706491084504131859285464390401248132201454558487259891285887629559211145297920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35458243775533889663709204061179431982807661851764670485598460658836443121959915839810199846489125767992733042279092963374361775496 : Int) * 36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 - (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * 124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205) * (14133750758664351338314313572901104831523341823770699550078382716353203022509706491084504131859285464390401248132201454558487259891285887629559211145297920 : Int) = (-4029206624361104836149654058382667471654717118232894907000164173598029058764043969893623255503162161282624234084509610752534550447217947465728141595072339 : Int) * 124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 * 36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) = N3.frac (-4029206624361104836149654058382667471654717118232894907000164173598029058764043969893623255503162161282624234084509610752534550447217947465728141595072339) (14133750758664351338314313572901104831523341823770699550078382716353203022509706491084504131859285464390401248132201454558487259891285887629559211145297920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14133750758664351338314313572901104831523341823770699550078382716353203022509706491084504131859285464390401248132201454558487259891285887629559211145297920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (269579901860510851637159606416723343496767841792501441003387121512474117708391313382806856763063153541381859743732480136079545209718435051528152678400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4029206624361104836149654058382667471654717118232894907000164173598029058764043969893623255503162161282624234084509610752534550447217947465728141595072339 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 14133750758664351338314313572901104831523341823770699550078382716353203022509706491084504131859285464390401248132201454558487259891285887629559211145297920) * (269579901860510851637159606416723343496767841792501441003387121512474117708391313382806856763063153541381859743732480136079545209718435051528152678400000000000000000000 : Int) = (857441727088257043002598791007575807504835891428435294278450810366491264722691535495988058722700639935363270211889986556890031429696840663371924749385107123178661228089 : Int) * 14133750758664351338314313572901104831523341823770699550078382716353203022509706491084504131859285464390401248132201454558487259891285887629559211145297920 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogK : Rat) * L2.lo)) = N3.frac (857441727088257043002598791007575807504835891428435294278450810366491264722691535495988058722700639935363270211889986556890031429696840663371924749385107123178661228089) (269579901860510851637159606416723343496767841792501441003387121512474117708391313382806856763063153541381859743732480136079545209718435051528152678400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35458243775533889663709204061179431982807661851764670485598460658836443121959915839810199846489125767992733042279092963374361775496 : Int) * 36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 + (688149063935069032823714317683212629701293232663566018549008697265768843122424890345248880232347461831050776742204241910122691879191689894611 : Int) * 124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205) * (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 : Int) = (-1343068874610410018973216967702802482346214464454299705949739446438430787289800653563118696645773507834572229491533504220345761392141158239583513458740623 : Int) * 124381305457566971887612134522775314490839449250723667499757626128528969658925619585507606263044182287117710724570964311936939203205 * 36711040931595717761855359929613259302658030711092726104099695367151176681843393483336374368465676530884159086057666115736330545172171136700153795182592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) = N3.frac (-1343068874610410018973216967702802482346214464454299705949739446438430787289800653563118696645773507834572229491533504220345761392141158239583513458740623) (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826784789492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1343068874610410018973216967702802482346214464454299705949739446438430787289800653563118696645773507834572229491533504220345761392141158239583513458740623 : Int) * 826784789492 + (1 : Int) * 4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640) * (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 : Int) = (-1343068874604711740155360578796273996956261690663427489137808674638487991640215298712199637332533057227009354437387018357258606668397667079134385209314703 : Int) * 4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 * 826784789492 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogUp - q11EdgeS000G029082F02LogDown) / q11EdgeS000G029082F02LogDown)) = N3.frac (-1343068874604711740155360578796273996956261690663427489137808674638487991640215298712199637332533057227009354437387018357258606668397667079134385209314703) (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (89859967286836950545719868805574447832255947264167147001129040504158039236130437794268952254354384513793953247910826712026515069906145017176050892800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1343068874604711740155360578796273996956261690663427489137808674638487991640215298712199637332533057227009354437387018357258606668397667079134385209314703 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640) * (89859967286836950545719868805574447832255947264167147001129040504158039236130437794268952254354384513793953247910826712026515069906145017176050892800000000000000000000 : Int) = (285813909032896553496862364258862544593728660574787561546391784066162845621025339530632331160092918606441450199869681741056994225209399371292822459965684024670010820077 : Int) * 4711250252888117112771437857633701610507780607923566516692794238784401007503235497028168043953095154796800416044067151519495753297095295876519737048432640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogUp - q11EdgeS000G029082F02LogDown) / q11EdgeS000G029082F02LogDown)) + ((q11EdgeS000G029082F02LogK : Rat) * L2.hi)) = N3.frac (285813909032896553496862364258862544593728660574787561546391784066162845621025339530632331160092918606441450199869681741056994225209399371292822459965684024670010820077) (89859967286836950545719868805574447832255947264167147001129040504158039236130437794268952254354384513793953247910826712026515069906145017176050892800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (269579901860510851637159606416723343496767841792501441003387121512474117708391313382806856763063153541381859743732480136079545209718435051528152678400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497171497457 : Int) * 269579901860510851637159606416723343496767841792501441003387121512474117708391313382806856763063153541381859743732480136079545209718435051528152678400000000000000000000 ≤ (857441727088257043002598791007575807504835891428435294278450810366491264722691535495988058722700639935363270211889986556890031429696840663371924749385107123178661228089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40418811560006500504186113480372055262564717143349556759176669721764759649094419765979501513029599513227720699105831155223165497265983581546649269502346164595603800064 rfl
  have hInt115 : (857441727088257043002598791007575807504835891428435294278450810366491264722691535495988058722700639935363270211889986556890031429696840663371924749385107123178661228089 : Int) * 1099511627776 < ((3497171497457 : Int)+1) * 269579901860510851637159606416723343496767841792501441003387121512474117708391313382806856763063153541381859743732480136079545209718435051528152678400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229161090300504351132973492936351288234203124649151884244210451790709358059296893616827355250033554028154139044626648980856379712452451469981503408897653835404396199935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogK : Rat) * L2.lo))) = N3.frac (3497171497457) 1099511627776 := root129_rdn_cert (3497171497457 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (89859967286836950545719868805574447832255947264167147001129040504158039236130437794268952254354384513793953247910826712026515069906145017176050892800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497171497500 : Int)-1) * 89859967286836950545719868805574447832255947264167147001129040504158039236130437794268952254354384513793953247910826712026515069906145017176050892800000000000000000000 < (285813909032896553496862364258862544593728660574787561546391784066162845621025339530632331160092918606441450199869681741056994225209399371292822459965684024670010820077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62949056533644179145192036027402740572673960294100614356014459487883470390616013084996554837861926169253668467783311331854798085615251609829917959002538034394931658751 rfl
  have hInt119 : (285813909032896553496862364258862544593728660574787561546391784066162845621025339530632331160092918606441450199869681741056994225209399371292822459965684024670010820077 : Int) * 1099511627776 ≤ (3497171497500 : Int) * 89859967286836950545719868805574447832255947264167147001129040504158039236130437794268952254354384513793953247910826712026515069906145017176050892800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26910910753192771400527832778171707259581986970066532645114581016274568845514424709272397416492458344540284780127515380171716984290893407346132933797461965605068341248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogUp - q11EdgeS000G029082F02LogDown) / q11EdgeS000G029082F02LogDown)) + ((q11EdgeS000G029082F02LogK : Rat) * L2.hi))) = N3.frac (3497171497500) 1099511627776 := root129_rup_cert (3497171497500 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082F02LogPositive.lo = N3.frac (3497171497457) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082F02LogPositive.hi = N3.frac (874292874375) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497171497457 : Int) * 1099511627776 = (3497171497457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogK : Rat) * L2.lo))) = q11EdgeS000G029082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497171497500 : Int) * 274877906944 = (874292874375 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082F02LogY * q11EdgeS000G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F02LogY) * q11EdgeS000G029082F02LogP6) / ((1 : Rat) - (q11EdgeS000G029082F02LogY ^ 2))))) + ((q11EdgeS000G029082F02LogUp - q11EdgeS000G029082F02LogDown) / q11EdgeS000G029082F02LogDown)) + ((q11EdgeS000G029082F02LogK : Rat) * L2.hi))) = q11EdgeS000G029082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082F02LogValue : QI := ⟨((3497171497457 : Rat) / 1099511627776), ((874292874375 : Rat) / 274877906944)⟩
theorem q11EdgeS000G029082F02LogValue_exact : logI q11EdgeS000G029082F02LogArgument = q11EdgeS000G029082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082F02LogArgument q11EdgeS000G029082F02LogK q11EdgeS000G029082F02LogPositive q11EdgeS000G029082F02LogValue q11EdgeS000G029082F02LogK_exact q11EdgeS000G029082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02LogArgument = N3.frac (602181413829486981405479760016085658480389081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (602181413829486981405479760016085658480389081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602181413829486981405479760016085658480389080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F02LogPositive.lo = N3.frac (3497171497457) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082F02LogPositive.hi = N3.frac (874292874375) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G029082F02LogValue.lo = N3.frac (3497171497457) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082F02LogValue.hi = N3.frac (874292874375) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497171497457 : Int) * 1099511627776 = (3497171497457 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082F02LogPositive.lo = q11EdgeS000G029082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874292874375 : Int) * 274877906944 = (874292874375 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G029082F02LogPositive.hi = q11EdgeS000G029082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082F02AtanMagnitude : Rat := ((24538016903467192785509 : Rat) / 259114404550000000000)
def q11EdgeS000G029082F02AtanReduced : Rat := ((259114404550000000000 : Rat) / 24538016903467192785509)
def q11EdgeS000G029082F02AtanRatio : Rat := ((259114404550000000000 : Rat) / 24538016903467192785509)
def q11EdgeS000G029082F02AtanDown : Rat := ((1451315839 : Rat) / 137438953472)
def q11EdgeS000G029082F02AtanUp : Rat := ((11610526713 : Rat) / 1099511627776)
def q11EdgeS000G029082F02AtanIndex : Nat := 0
theorem q11EdgeS000G029082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082F02AtanArgument = q11EdgeS000G029082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082F02AtanArgument = N3.frac (24538016903467192785509) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (24538016903467192785509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24538016903467192785509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082F02AtanMagnitude = N3.frac (24538016903467192785509) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24538016903467192785509 : Int) * 259114404550000000000 = (24538016903467192785509 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082F02AtanArgument = q11EdgeS000G029082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082F02AtanMagnitude = q11EdgeS000G029082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G029082F02AtanMagnitude = N3.frac (24538016903467192785509) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (24538016903467192785509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24278902498917192785508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (24538016903467192785509 : Int) = (259114404550000000000 : Int) * 1 * (24538016903467192785509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082F02AtanMagnitude) = N3.frac (259114404550000000000) (24538016903467192785509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082F02AtanReduced = N3.frac (259114404550000000000) (24538016903467192785509) := rfl
  have hInt14 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 24538016903467192785509 = (259114404550000000000 : Int) * 24538016903467192785509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082F02AtanMagnitude) = q11EdgeS000G029082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082F02AtanIndex_exact : atIdx q11EdgeS000G029082F02AtanReduced = q11EdgeS000G029082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G029082F02AtanReduced = N3.frac (259114404550000000000) (24538016903467192785509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24538016903467192785509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24538016903467192785508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 24538016903467192785509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22465101667067192785508 rfl
  have hBridge13 : q11EdgeS000G029082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082F02AtanIndex]
theorem q11EdgeS000G029082F02AtanRatio_exact : (q11EdgeS000G029082F02AtanReduced - (q11EdgeS000G029082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082F02AtanReduced * ((q11EdgeS000G029082F02AtanIndex : Rat) / 4)) = q11EdgeS000G029082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G029082F02AtanReduced = N3.frac (259114404550000000000) (24538016903467192785509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 24538016903467192785509) * (24538016903467192785509 : Int) = (259114404550000000000 : Int) * 24538016903467192785509 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082F02AtanReduced - ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (24538016903467192785509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24538016903467192785509 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082F02AtanReduced * ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082F02AtanReduced * ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (24538016903467192785509 : Int) = (259114404550000000000 : Int) * 24538016903467192785509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F02AtanReduced - ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F02AtanReduced * ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (24538016903467192785509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082F02AtanRatio = N3.frac (259114404550000000000) (24538016903467192785509) := rfl
  have hInt35 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24538016903467192785509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 24538016903467192785509 = (259114404550000000000 : Int) * 24538016903467192785509 := rfl
  have hBridge38 : ((q11EdgeS000G029082F02AtanReduced - ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F02AtanReduced * ((q11EdgeS000G029082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082F02AtanDown_exact : rdn q11EdgeS000G029082F02AtanRatio = q11EdgeS000G029082F02AtanDown := by
  have hBridge1 : q11EdgeS000G029082F02AtanRatio = N3.frac (259114404550000000000) (24538016903467192785509) := rfl
  have hInt2 : 0 < (24538016903467192785509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11610526712 : Int) * 24538016903467192785509 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9766113528994068983592 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((11610526712 : Int)+1) * 24538016903467192785509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14771903374473123801916 rfl
  have hBridge5 : (rdn q11EdgeS000G029082F02AtanRatio) = N3.frac (11610526712) 1099511627776 := root129_rdn_cert (11610526712 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11610526712 : Int) * 137438953472 = (1451315839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082F02AtanRatio) = q11EdgeS000G029082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082F02AtanUp_exact : rup q11EdgeS000G029082F02AtanRatio = q11EdgeS000G029082F02AtanUp := by
  have hBridge1 : q11EdgeS000G029082F02AtanRatio = N3.frac (259114404550000000000) (24538016903467192785509) := rfl
  have hInt2 : 0 < (24538016903467192785509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11610526713 : Int)-1) * 24538016903467192785509 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9766113528994068983591 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (11610526713 : Int) * 24538016903467192785509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14771903374473123801917 rfl
  have hBridge5 : (rup q11EdgeS000G029082F02AtanRatio) = N3.frac (11610526713) 1099511627776 := root129_rup_cert (11610526713 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F02AtanUp = N3.frac (11610526713) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11610526713 : Int) * 1099511627776 = (11610526713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082F02AtanRatio) = q11EdgeS000G029082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082F02AtanH0 : Rat := ((8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G029082F02AtanH1 : Rat := ((147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G029082F02AtanH2 : Rat := ((4670438770513575471276949533873841387493558163726603942825324747150277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G029082F02AtanH3 : Rat := ((35321317058362766451464870268683688978336795199 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G029082F02AtanH4 : Rat := ((207765168387283598937335 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G029082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F02AtanP1 : Rat := ((2106317664532273921 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G029082F02AtanP2 : Rat := ((4436574103920692820060996614976714241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G029082F02AtanP3 : Rat := ((9344834405094599636113379367940074281920036036753608961 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G029082F02AtanP4 : Rat := ((19683189779579698454448988193664575390214252770799516760047130656572206081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G029082F02AtanP5 : Rat := ((41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G029082F02AtanP6 : Rat := ((87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G029082F02AtanH6_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 6 0 = q11EdgeS000G029082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082F02AtanH5_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 5 1 = q11EdgeS000G029082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2106317664532273921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH6)) = q11EdgeS000G029082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F02AtanDown ^ 2) 5 0 q11EdgeS000G029082F02AtanH6 q11EdgeS000G029082F02AtanH5 q11EdgeS000G029082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_376d74d911e6bba3 : q11EdgeS000G029082F02AtanH4 = N3.frac (207765168387283598937335) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanH4_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 4 2 = q11EdgeS000G029082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH4 = N3.frac (207765168387283598937335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_376d74d911e6bba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2106317664532273921 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-2106317664532273921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH5) = N3.frac (-2106317664532273921) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-2106317664532273921 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207765168387283598937335 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH5)) = N3.frac (207765168387283598937335) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207765168387283598937335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207765168387283598937335 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH5)) = q11EdgeS000G029082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F02AtanDown ^ 2) 4 1 q11EdgeS000G029082F02AtanH5 q11EdgeS000G029082F02AtanH4 q11EdgeS000G029082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81cc551b9aaba2bf : q11EdgeS000G029082F02AtanH3 = N3.frac (35321317058362766451464870268683688978336795199) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanH3_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 3 3 = q11EdgeS000G029082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH3 = N3.frac (35321317058362766451464870268683688978336795199) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_81cc551b9aaba2bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F02AtanH4 = N3.frac (207765168387283598937335) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_376d74d911e6bba3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2106317664532273921 : Int) * (207765168387283598937335 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-437619444248657818243925027330806733740535 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH4) = N3.frac (-437619444248657818243925027330806733740535) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-437619444248657818243925027330806733740535 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35321317058362766451464870268683688978336795199 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH4)) = N3.frac (35321317058362766451464870268683688978336795199) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35321317058362766451464870268683688978336795199 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35321317058362766451464870268683688978336795199 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH4)) = q11EdgeS000G029082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F02AtanDown ^ 2) 3 2 q11EdgeS000G029082F02AtanH4 q11EdgeS000G029082F02AtanH3 q11EdgeS000G029082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b95ec55c937dcbcc : q11EdgeS000G029082F02AtanH2 = N3.frac (4670438770513575471276949533873841387493558163726603942825324747150277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanH2_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 2 4 = q11EdgeS000G029082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH2 = N3.frac (4670438770513575471276949533873841387493558163726603942825324747150277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b95ec55c937dcbcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F02AtanH3 = N3.frac (35321317058362766451464870268683688978336795199) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_81cc551b9aaba2bf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2106317664532273921 : Int) * (35321317058362766451464870268683688978336795199 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-74397914054574629822165990461925342815421495710047905175145705279 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH3) = N3.frac (-74397914054574629822165990461925342815421495710047905175145705279) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-74397914054574629822165990461925342815421495710047905175145705279 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670438770513575471276949533873841387493558163726603942825324747150277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH3)) = N3.frac (4670438770513575471276949533873841387493558163726603942825324747150277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670438770513575471276949533873841387493558163726603942825324747150277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670438770513575471276949533873841387493558163726603942825324747150277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH3)) = q11EdgeS000G029082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F02AtanDown ^ 2) 2 3 q11EdgeS000G029082F02AtanH3 q11EdgeS000G029082F02AtanH2 q11EdgeS000G029082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_29a61c58c7e02495 : q11EdgeS000G029082F02AtanH1 = N3.frac (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanH1_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 1 5 = q11EdgeS000G029082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH1 = N3.frac (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_29a61c58c7e02495
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F02AtanH2 = N3.frac (4670438770513575471276949533873841387493558163726603942825324747150277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b95ec55c937dcbcc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2106317664532273921 : Int) * (4670438770513575471276949533873841387493558163726603942825324747150277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-9837427683449139124119443439061043267326102121122026517553347034120657528856939515026117 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH2) = N3.frac (-9837427683449139124119443439061043267326102121122026517553347034120657528856939515026117) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-9837427683449139124119443439061043267326102121122026517553347034120657528856939515026117 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH2)) = N3.frac (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH2)) = q11EdgeS000G029082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F02AtanDown ^ 2) 1 4 q11EdgeS000G029082F02AtanH2 q11EdgeS000G029082F02AtanH1 q11EdgeS000G029082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_89c025dc292d0e01 : q11EdgeS000G029082F02AtanH0 = N3.frac (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanH0_exact : hsum (-q11EdgeS000G029082F02AtanDown ^ 2) 0 6 = q11EdgeS000G029082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge8 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (-2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F02AtanH0 = N3.frac (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_89c025dc292d0e01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F02AtanH1 = N3.frac (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_29a61c58c7e02495
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2106317664532273921 : Int) * (147038697113962265213379303688612924957635548565638651066278835340735279419137011538098971963 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-309710205100949404099973635242513063131561972236613986506053956299737244354630485238324333193513835124815076923 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH1) = N3.frac (-309710205100949404099973635242513063131561972236613986506053956299737244354630485238324333193513835124815076923) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-309710205100949404099973635242513063131561972236613986506053956299737244354630485238324333193513835124815076923 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH1)) = N3.frac (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F02AtanDown ^ 2)) * q11EdgeS000G029082F02AtanH1)) = q11EdgeS000G029082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F02AtanDown ^ 2) 0 5 q11EdgeS000G029082F02AtanH1 q11EdgeS000G029082F02AtanH0 q11EdgeS000G029082F02AtanH1_exact hBridge33
theorem q11EdgeS000G029082F02AtanP0_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f4c6a0e29cfbf50 : q11EdgeS000G029082F02AtanP1 = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanP1_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP1 = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f4c6a0e29cfbf50
  have hBridge2 : q11EdgeS000G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge10 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2106317664532273921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02AtanP0 * (q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2106317664532273921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2106317664532273921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F02AtanP0 * (q11EdgeS000G029082F02AtanDown ^ 2)) = q11EdgeS000G029082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02AtanDown ^ 2) 0 q11EdgeS000G029082F02AtanP0 q11EdgeS000G029082F02AtanP1 q11EdgeS000G029082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2bcc2b977ecd81f6 : q11EdgeS000G029082F02AtanP2 = N3.frac (4436574103920692820060996614976714241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanP2_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP2 = N3.frac (4436574103920692820060996614976714241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2bcc2b977ecd81f6
  have hBridge2 : q11EdgeS000G029082F02AtanP1 = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f4c6a0e29cfbf50
  have hBridge3 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge10 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2106317664532273921 : Int) * (2106317664532273921 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4436574103920692820060996614976714241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02AtanP1 * (q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (4436574103920692820060996614976714241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4436574103920692820060996614976714241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4436574103920692820060996614976714241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F02AtanP1 * (q11EdgeS000G029082F02AtanDown ^ 2)) = q11EdgeS000G029082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02AtanDown ^ 2) 1 q11EdgeS000G029082F02AtanP1 q11EdgeS000G029082F02AtanP2 q11EdgeS000G029082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1e9a796e3364684 : q11EdgeS000G029082F02AtanP3 = N3.frac (9344834405094599636113379367940074281920036036753608961) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanP3_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP3 = N3.frac (9344834405094599636113379367940074281920036036753608961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f1e9a796e3364684
  have hBridge2 : q11EdgeS000G029082F02AtanP2 = N3.frac (4436574103920692820060996614976714241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2bcc2b977ecd81f6
  have hBridge3 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge10 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4436574103920692820060996614976714241 : Int) * (2106317664532273921 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9344834405094599636113379367940074281920036036753608961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02AtanP2 * (q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (9344834405094599636113379367940074281920036036753608961) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9344834405094599636113379367940074281920036036753608961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9344834405094599636113379367940074281920036036753608961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F02AtanP2 * (q11EdgeS000G029082F02AtanDown ^ 2)) = q11EdgeS000G029082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02AtanDown ^ 2) 2 q11EdgeS000G029082F02AtanP2 q11EdgeS000G029082F02AtanP3 q11EdgeS000G029082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e995bee1003ae0e3 : q11EdgeS000G029082F02AtanP4 = N3.frac (19683189779579698454448988193664575390214252770799516760047130656572206081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanP4_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP4 = N3.frac (19683189779579698454448988193664575390214252770799516760047130656572206081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e995bee1003ae0e3
  have hBridge2 : q11EdgeS000G029082F02AtanP3 = N3.frac (9344834405094599636113379367940074281920036036753608961) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f1e9a796e3364684
  have hBridge3 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge10 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9344834405094599636113379367940074281920036036753608961 : Int) * (2106317664532273921 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (19683189779579698454448988193664575390214252770799516760047130656572206081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02AtanP3 * (q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (19683189779579698454448988193664575390214252770799516760047130656572206081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19683189779579698454448988193664575390214252770799516760047130656572206081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (19683189779579698454448988193664575390214252770799516760047130656572206081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F02AtanP3 * (q11EdgeS000G029082F02AtanDown ^ 2)) = q11EdgeS000G029082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02AtanDown ^ 2) 3 q11EdgeS000G029082F02AtanP3 q11EdgeS000G029082F02AtanP4 q11EdgeS000G029082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_305a76eeae70e1f7 : q11EdgeS000G029082F02AtanP5 = N3.frac (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanP5_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP5 = N3.frac (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_305a76eeae70e1f7
  have hBridge2 : q11EdgeS000G029082F02AtanP4 = N3.frac (19683189779579698454448988193664575390214252770799516760047130656572206081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e995bee1003ae0e3
  have hBridge3 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge10 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19683189779579698454448988193664575390214252770799516760047130656572206081 : Int) * (2106317664532273921 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02AtanP4 * (q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F02AtanP4 * (q11EdgeS000G029082F02AtanDown ^ 2)) = q11EdgeS000G029082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02AtanDown ^ 2) 4 q11EdgeS000G029082F02AtanP4 q11EdgeS000G029082F02AtanP5 q11EdgeS000G029082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4695b4b454efcf96 : q11EdgeS000G029082F02AtanP6 = N3.frac (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanP6_exact : (q11EdgeS000G029082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G029082F02AtanP6 = N3.frac (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4695b4b454efcf96
  have hBridge2 : q11EdgeS000G029082F02AtanP5 = N3.frac (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_305a76eeae70e1f7
  have hBridge3 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451315839 : Int) * (1451315839 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106317664532273921 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F02AtanDown ^ 2) = (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanDown) := pow_two q11EdgeS000G029082F02AtanDown
  have hBridge10 : (q11EdgeS000G029082F02AtanDown ^ 2) = N3.frac (2106317664532273921) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41459050327069833952163415047590350875792524257445410906749893865229457739231507334353913601 : Int) * (2106317664532273921 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F02AtanP5 * (q11EdgeS000G029082F02AtanDown ^ 2)) = N3.frac (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F02AtanP5 * (q11EdgeS000G029082F02AtanDown ^ 2)) = q11EdgeS000G029082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F02AtanDown ^ 2) 5 q11EdgeS000G029082F02AtanP5 q11EdgeS000G029082F02AtanP6 q11EdgeS000G029082F02AtanP5_exact hBridge19
def q11EdgeS000G029082F02AtanSeries : QI := ⟨((2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Rat) / (45045 * 2 ^ 481)), ((2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G029082F02AtanShifted : QI := ⟨((2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Rat) / (45045 * 2 ^ 481)), ((2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G029082F02AtanPositive : QI := ⟨((8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G029082F02AtanValue : QI := ⟨((857749365495 : Rat) / 549755813888), ((107218670687 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_45ca0dc4b9602609 : q11EdgeS000G029082F02AtanSeries.lo = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fb01b216913c98c : q11EdgeS000G029082F02AtanSeries.hi = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanSeries_exact : atser q11EdgeS000G029082F02AtanRatio = q11EdgeS000G029082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082F02AtanRatio q11EdgeS000G029082F02AtanDown q11EdgeS000G029082F02AtanUp q11EdgeS000G029082F02AtanH0 q11EdgeS000G029082F02AtanP6 q11EdgeS000G029082F02AtanSeries
    q11EdgeS000G029082F02AtanDown_exact q11EdgeS000G029082F02AtanUp_exact q11EdgeS000G029082F02AtanH0_exact q11EdgeS000G029082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02AtanDown = N3.frac (1451315839) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G029082F02AtanUp = N3.frac (11610526713) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082F02AtanH0 = N3.frac (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_89c025dc292d0e01
  have hBridge7 : q11EdgeS000G029082F02AtanP6 = N3.frac (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4695b4b454efcf96
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1451315839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1451315839 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1451315839 : Int) * (8332695140289703156464239500668811553990170230762307618462275479595423037306294464274919913775707407514665589367237 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (12093372438660773239584846024410097301612137706211622090864669227518158765948113050400210921319198453955661794636941045766843 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanH0) = N3.frac (12093372438660773239584846024410097301612137706211622090864669227518158765948113050400210921319198453955661794636941045766843) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1451315839 : Int) * (87325930058639739893514525087839904045770981505029623377623640585249973623264358719259752180912963658099499521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) = N3.frac (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) / (13 : Rat)) = N3.frac (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12093372438660773239584846024410097301612137706211622090864669227518158765948113050400210921319198453955661794636941045766843 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanH0) - ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) / (13 : Rat))) = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12093372438660773239584846024410097301612137706211622090864669227518158765948113050400210921319198453955661794636941045766843 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (126737505449510053302297803636544919037867606424825550572149867762216516493775782693439432695373777637431184292800213119 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2969685506797941358624210296498877447781419988417793527350089067539840261347893027591978824521461402980235370419270717185306180996228841192905107191 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanH0) + ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) / (13 : Rat))) = N3.frac (2969685506797941358624210296498877447781419988417793527350089067539840261347893027591978824521461402980235370419270717185306180996228841192905107191) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11610526713 : Int) * 137438953472 - (1451315839 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G029082F02AtanUp - q11EdgeS000G029082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2969685506797941358624210296498877447781419988417793527350089067539840261347893027591978824521461402980235370419270717185306180996228841192905107191 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanH0) + ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F02AtanUp - q11EdgeS000G029082F02AtanDown)) = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082F02AtanSeries.lo = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_45ca0dc4b9602609
  have hBridge52 : q11EdgeS000G029082F02AtanSeries.hi = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1fb01b216913c98c
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanH0) - ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) / (13 : Rat))) = q11EdgeS000G029082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanH0) + ((q11EdgeS000G029082F02AtanDown * q11EdgeS000G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F02AtanUp - q11EdgeS000G029082F02AtanDown)) = q11EdgeS000G029082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1fb280f460fb320 : q11EdgeS000G029082F02AtanShifted.lo = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e680c6cb8036b321 : q11EdgeS000G029082F02AtanShifted.hi = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanShifted_exact : atanS q11EdgeS000G029082F02AtanReduced = q11EdgeS000G029082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082F02AtanReduced q11EdgeS000G029082F02AtanRatio q11EdgeS000G029082F02AtanIndex q11EdgeS000G029082F02AtanSeries q11EdgeS000G029082F02AtanShifted
    q11EdgeS000G029082F02AtanIndex_exact q11EdgeS000G029082F02AtanRatio_exact q11EdgeS000G029082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02AtanSeries.lo = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_45ca0dc4b9602609
  have hBridge5 : q11EdgeS000G029082F02AtanSeries.hi = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1fb01b216913c98c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082F02AtanSeries.lo) = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082F02AtanSeries.hi) = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082F02AtanShifted.lo = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1fb280f460fb320
  have hBridge17 : q11EdgeS000G029082F02AtanShifted.hi = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e680c6cb8036b321
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082F02AtanSeries.lo) = q11EdgeS000G029082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082F02AtanSeries.hi) = q11EdgeS000G029082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ffd155cd0cc9721 : q11EdgeS000G029082F02AtanPositive.lo = N3.frac (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_022fcc1af420eb6e : q11EdgeS000G029082F02AtanPositive.hi = N3.frac (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F02AtanPositive_exact : atanP q11EdgeS000G029082F02AtanMagnitude = q11EdgeS000G029082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082F02AtanMagnitude q11EdgeS000G029082F02AtanReduced q11EdgeS000G029082F02AtanShifted q11EdgeS000G029082F02AtanPositive
    q11EdgeS000G029082F02AtanReduced_exact q11EdgeS000G029082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02AtanMagnitude = N3.frac (24538016903467192785509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (24538016903467192785509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24278902498917192785508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082F02AtanShifted.lo = N3.frac (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1fb280f460fb320
  have hBridge24 : q11EdgeS000G029082F02AtanShifted.hi = N3.frac (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e680c6cb8036b321
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (2969685507053726126873394768255082845643257209120604270257590958363119370895485970819072648398244808288059431440243746761511337129166857836350007031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F02AtanShifted.hi) = N3.frac (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (2969685506797941358624209418207964682676750603494014326093800135117327737306827562593395232361002101114061304884002138245027153598121692087428192521 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F02AtanShifted.lo) = N3.frac (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082F02AtanPositive.lo = N3.frac (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0ffd155cd0cc9721
  have hBridge46 : q11EdgeS000G029082F02AtanPositive.hi = N3.frac (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_022fcc1af420eb6e
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F02AtanShifted.hi) = q11EdgeS000G029082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F02AtanShifted.lo) = q11EdgeS000G029082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082F02AtanValue_exact : atanI q11EdgeS000G029082F02AtanArgument = q11EdgeS000G029082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082F02AtanArgument q11EdgeS000G029082F02AtanMagnitude q11EdgeS000G029082F02AtanPositive q11EdgeS000G029082F02AtanValue
    q11EdgeS000G029082F02AtanMagnitude_exact q11EdgeS000G029082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02AtanArgument = N3.frac (24538016903467192785509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (24538016903467192785509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24538016903467192785509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F02AtanPositive.lo = N3.frac (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0ffd155cd0cc9721
  have hBridge10 : q11EdgeS000G029082F02AtanPositive.hi = N3.frac (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_022fcc1af420eb6e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715498730990 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3547684450875761049161151225221419659157460435772959053424294931468300005246704457783357079093381993844314506510722335920686060088021005499988537393967892858404864 rfl
  have hInt13 : (8369416147960975116297904164908507071025004410463728789445049603031216553540396998047700236068174655549920795484925781442150506288327754028059041858791916217700389 : Int) * 1099511627776 < ((1715498730990 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1816510932157376083963545400146056851555949115326575000013919379991236355499158211525083640987756458338241802707255620024346214710316580392568262606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G029082F02AtanPositive.lo) = N3.frac (1715498730990) 1099511627776 := root129_rdn_cert (1715498730990 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715498730992 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3547684480365755454792936203818121737194035192822975718303635468100957160951869604257985602309268994462580766900700901885826779418550495262068443411404597911093247 rfl
  have hInt17 : (8369416147965853823604868600190965507296525923025277436497590322189565168967283855284351201106256895287568615207696311511986707472689837063188137988299656393256923 : Int) * 1099511627776 ≤ (1715498730992 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1816510902667381678331760421549354773519374358276558335134578843358579199793993065050455117771869457719975542317277054059205495379787090630488356588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G029082F02AtanPositive.hi) = N3.frac (1715498730992) 1099511627776 := root129_rup_cert (1715498730992 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082F02AtanValue.lo = N3.frac (857749365495) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G029082F02AtanValue.hi = N3.frac (107218670687) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715498730990 : Int) * 549755813888 = (857749365495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082F02AtanPositive.lo) = q11EdgeS000G029082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715498730992 : Int) * 68719476736 = (107218670687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082F02AtanPositive.hi) = q11EdgeS000G029082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082F02 : EV := ⟨⟨((1636312229375 : Rat) / 549755813888), ((409078057357 : Rat) / 137438953472)⟩, ⟨((3497171497457 : Rat) / 2199023255552), ((874292874375 : Rat) / 549755813888)⟩, ⟨((857749365495 : Rat) / 549755813888), ((107218670687 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G029082F02AtU_exact : edge q11EdgeS000G029082F02U q11EdgeS000G029082Y = q11EdgeS000G029082F02 := by
  refine q11Edge082_exact q11EdgeS000G029082F02U q11EdgeS000G029082Y q11EdgeS000G029082F02LogArgument q11EdgeS000G029082F02AtanArgument q11EdgeS000G029082F02LogValue q11EdgeS000G029082F02AtanValue q11EdgeS000G029082F02
    q11EdgeS000G029082F02LogArgument_exact q11EdgeS000G029082F02AtanArgument_exact q11EdgeS000G029082F02LogValue_exact q11EdgeS000G029082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F02U = N3.frac (24538016903467192785509) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (24538016903467192785509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24538016903467192785509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082F02LogValue.lo = N3.frac (3497171497457) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082F02LogValue.hi = N3.frac (874292874375) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497171497457 : Int) * (2199023255552 : Int) = (3497171497457 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) = N3.frac (3497171497457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874292874375 : Int) * (549755813888 : Int) = (874292874375 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) = N3.frac (874292874375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082F02AtanValue.lo = N3.frac (857749365495) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G029082F02AtanValue.hi = N3.frac (107218670687) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497171497457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298148241905 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298148241905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200149420387370533289335980032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24538016903467192785509 : Int) * (1298148241905 : Int) * (2200149420387370533289335980032000 : Int) = (6370796700614221682670841622110929 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) - (1 : Rat))) = N3.frac (6370796700614221682670841622110929) (2200149420387370533289335980032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (857749365495 : Int) * (4297166836694083072830734336 : Int) = (347273775145901939066015625 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.lo) = N3.frac (347273775145901939066015625) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200149420387370533289335980032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200149420387370533289335980032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6370796700614221682670841622110929 : Int) * 4297166836694083072830734336 + (347273775145901939066015625 : Int) * 2200149420387370533289335980032000) * (2200149420387370533289335980032000 : Int) = (6548600873488923475472641622110929 : Int) * 2200149420387370533289335980032000 * 4297166836694083072830734336 := rfl
  have hBridge57 : ((q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.lo)) = N3.frac (6548600873488923475472641622110929) (2200149420387370533289335980032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874292874375 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324537060487 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) - (1 : Rat)) = N3.frac (324537060487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24538016903467192785509 : Int) * (324537060487 : Int) * (2750186775484213166611669975040000 : Int) = (7963495876031560785050824350082883 : Int) * 5002560602377731205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) - (1 : Rat))) = N3.frac (7963495876031560785050824350082883) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537145854586760384103841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (107218670687 : Int) * (537145854586760384103841792 : Int) = (43409221893288350665390625 : Int) * 1000512120475546241 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.hi) = N3.frac (43409221893288350665390625) (537145854586760384103841792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537145854586760384103841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7963495876031560785050824350082883 : Int) * 537145854586760384103841792 + (43409221893288350665390625 : Int) * 2750186775484213166611669975040000) * (2750186775484213166611669975040000 : Int) = (8185751092125197140457624350082883 : Int) * 2750186775484213166611669975040000 * 537145854586760384103841792 := rfl
  have hBridge77 : ((q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.hi)) = N3.frac (8185751092125197140457624350082883) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200149420387370533289335980032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3272624458750 : Int) * 2200149420387370533289335980032000 ≤ (6548600873488923475472641622110929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796987981111382082751810349563904 rfl
  have hInt80 : (6548600873488923475472641622110929 : Int) * 1099511627776 < ((3272624458750 : Int)+1) * 2200149420387370533289335980032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403161439275988450537525630468095 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.lo))) = N3.frac (3272624458750) 1099511627776 := root129_rdn_cert (3272624458750 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750186775484213166611669975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3272624458856 : Int)-1) * 2750186775484213166611669975040000 < (8185751092125197140457624350082883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2544748111480648716433410865758207 rfl
  have hInt84 : (8185751092125197140457624350082883 : Int) * 1099511627776 ≤ (3272624458856 : Int) * 2750186775484213166611669975040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205438664003564450178259109281792 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.hi))) = N3.frac (3272624458856) 1099511627776 := root129_rup_cert (3272624458856 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082F02.g.lo = N3.frac (1636312229375) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3272624458750 : Int) * 549755813888 = (1636312229375 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.lo))) = q11EdgeS000G029082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082F02.g.hi = N3.frac (409078057357) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3272624458856 : Int) * 137438953472 = (409078057357 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F02AtanValue.hi))) = q11EdgeS000G029082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082F02.l.lo = N3.frac (3497171497457) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497171497457 : Int) * 2199023255552 = (3497171497457 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.lo) = q11EdgeS000G029082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082F02.l.hi = N3.frac (874292874375) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874292874375 : Int) * 549755813888 = (874292874375 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F02LogValue.hi) = q11EdgeS000G029082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082F02.a.lo = N3.frac (857749365495) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857749365495 : Int) * 549755813888 = (857749365495 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G029082F02AtanValue.lo = q11EdgeS000G029082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082F02.a.hi = N3.frac (107218670687) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107218670687 : Int) * 68719476736 = (107218670687 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G029082F02AtanValue.hi = q11EdgeS000G029082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082F02_exact : edge (q11EdgeS000G029082X + frequencyEdge 2) q11EdgeS000G029082Y = q11EdgeS000G029082F02 := by
  rw [q11EdgeS000G029082F02U_exact]
  exact q11EdgeS000G029082F02AtU_exact

end Li2Lean.P0.Q11Data
end
