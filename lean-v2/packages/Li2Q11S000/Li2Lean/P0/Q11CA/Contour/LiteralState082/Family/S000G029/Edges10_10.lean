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
def q11EdgeS000G029082F01U : Rat := ((19535456301089461580509 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082F01LogArgument : Rat := ((381701193166421249255014429048805168288699081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082F01AtanArgument : Rat := ((19535456301089461580509 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082F01U_exact : q11EdgeS000G029082X + frequencyEdge 1 = q11EdgeS000G029082F01U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 2 + (3 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (19535456301089461580509 : Int) * 5002560602377731205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G029082X + frequencyEdge 1) = N3.frac (19535456301089461580509) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082F01U = N3.frac (19535456301089461580509) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19535456301089461580509 : Int) * 5002560602377731205000 = (19535456301089461580509 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X + frequencyEdge 1) = q11EdgeS000G029082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082F01LogArgument_exact : q11EdgeS000G029082F01U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082F01LogArgument := by
  have hBridge1 : q11EdgeS000G029082F01U = N3.frac (19535456301089461580509) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19535456301089461580509 : Int) * (19535456301089461580509 : Int) * (25025612580461848892700651683230752025000000 : Int) = (381634052891775948194311929048805168288699081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082F01U * q11EdgeS000G029082F01U) = N3.frac (381634052891775948194311929048805168288699081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01U ^ 2) = (q11EdgeS000G029082F01U * q11EdgeS000G029082F01U) := pow_two q11EdgeS000G029082F01U
  have hBridge8 : (q11EdgeS000G029082F01U ^ 2) = N3.frac (381634052891775948194311929048805168288699081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381634052891775948194311929048805168288699081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (381701193166421249255014429048805168288699081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082F01U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (381701193166421249255014429048805168288699081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082F01LogArgument = N3.frac (381701193166421249255014429048805168288699081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381701193166421249255014429048805168288699081 : Int) * 25025612580461848892700651683230752025000000 = (381701193166421249255014429048805168288699081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082F01U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082F01AtanArgument_exact : q11EdgeS000G029082F01U / q11EdgeS000G029082Y = q11EdgeS000G029082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G029082F01U = N3.frac (19535456301089461580509) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19535456301089461580509 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (19535456301089461580509 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082F01U / q11EdgeS000G029082Y) = N3.frac (19535456301089461580509) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082F01AtanArgument = N3.frac (19535456301089461580509) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19535456301089461580509 : Int) * 259114404550000000000 = (19535456301089461580509 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082F01U / q11EdgeS000G029082Y) = q11EdgeS000G029082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082F01LogK : Int := 4
def q11EdgeS000G029082F01LogDown : Rat := ((1048138429361 : Rat) / 1099511627776)
def q11EdgeS000G029082F01LogUp : Rat := ((524069214681 : Rat) / 549755813888)
def q11EdgeS000G029082F01LogY : Rat := ((-51373198415 : Rat) / 2147650057137)
theorem q11EdgeS000G029082F01LogK_exact : logRed q11EdgeS000G029082F01LogArgument = q11EdgeS000G029082F01LogK := by
  have hBridge1 : q11EdgeS000G029082F01LogArgument = N3.frac (381701193166421249255014429048805168288699081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9864379654704688135282435847136479557995321 : Int) * 381701193166421249255014429048805168288699081 + (-150455677036532390902700687231869459539869735 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082F01LogArgument.num = (381701193166421249255014429048805168288699081 : Int) ∧ q11EdgeS000G029082F01LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (9864379654704688135282435847136479557995321) (-150455677036532390902700687231869459539869735) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381701193166421249255014429048805168288699081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381701193166421249255014429048805168288699081 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381701193166421249255014429048805168288699081 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (381701193166421249255014429048805168288699081 : Int) * 1 * (400409801287389582283210426931692032400000000 : Int) = (381701193166421249255014429048805168288699081 : Int) * 25025612580461848892700651683230752025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082F01LogArgument / pow2z (4 : Int)) = N3.frac (381701193166421249255014429048805168288699081) (400409801287389582283210426931692032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400409801287389582283210426931692032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400409801287389582283210426931692032399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381701193166421249255014429048805168288699081 : Int) * 3 ≤ (4 : Int) * 400409801287389582283210426931692032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456535625650294581367798420580352624733902757 rfl
  have hBridge42 : (q11EdgeS000G029082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400409801287389582283210426931692032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400409801287389582283210426931692032399999999 rfl
  have hInt45 : (2 : Int) * 400409801287389582283210426931692032400000000 ≤ (381701193166421249255014429048805168288699081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344283976924484583198622433283031440066097243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G029082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381701193166421249255014429048805168288699081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G029082F01LogDown_exact : rdn (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK) = q11EdgeS000G029082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogArgument = N3.frac (381701193166421249255014429048805168288699081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400409801287389582283210426931692032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381701193166421249255014429048805168288699081 : Int) * 1 * (400409801287389582283210426931692032400000000 : Int) = (381701193166421249255014429048805168288699081 : Int) * 25025612580461848892700651683230752025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK) = N3.frac (381701193166421249255014429048805168288699081) (400409801287389582283210426931692032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400409801287389582283210426931692032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048138429361 : Int) * 400409801287389582283210426931692032400000000 ≤ (381701193166421249255014429048805168288699081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338602882858293048977088659095219559345273856 rfl
  have hInt18 : (381701193166421249255014429048805168288699081 : Int) * 1099511627776 < ((1048138429361 : Int)+1) * 400409801287389582283210426931692032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61806918429096533306121767836472473054726143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK)) = N3.frac (1048138429361) 1099511627776 := root129_rdn_cert (1048138429361 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F01LogDown = N3.frac (1048138429361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048138429361 : Int) * 1099511627776 = (1048138429361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK)) = q11EdgeS000G029082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F01LogUp_exact : rup (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK) = q11EdgeS000G029082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogArgument = N3.frac (381701193166421249255014429048805168288699081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400409801287389582283210426931692032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381701193166421249255014429048805168288699081 : Int) * 1 * (400409801287389582283210426931692032400000000 : Int) = (381701193166421249255014429048805168288699081 : Int) * 25025612580461848892700651683230752025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK) = N3.frac (381701193166421249255014429048805168288699081) (400409801287389582283210426931692032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400409801287389582283210426931692032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048138429362 : Int)-1) * 400409801287389582283210426931692032400000000 < (381701193166421249255014429048805168288699081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338602882858293048977088659095219559345273855 rfl
  have hInt18 : (381701193166421249255014429048805168288699081 : Int) * 1099511627776 ≤ (1048138429362 : Int) * 400409801287389582283210426931692032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61806918429096533306121767836472473054726144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK)) = N3.frac (1048138429362) 1099511627776 := root129_rup_cert (1048138429362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F01LogUp = N3.frac (524069214681) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048138429362 : Int) * 549755813888 = (524069214681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082F01LogArgument / pow2z q11EdgeS000G029082F01LogK)) = q11EdgeS000G029082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F01LogY_exact : logCoordinate q11EdgeS000G029082F01LogDown = q11EdgeS000G029082F01LogY := by
  have hBridge1 : q11EdgeS000G029082F01LogDown = N3.frac (1048138429361) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048138429361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51373198415 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082F01LogDown - (1 : Rat)) = N3.frac (-51373198415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048138429361 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147650057137 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082F01LogDown + (1 : Rat)) = N3.frac (2147650057137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51373198415 : Int) * 1099511627776 * (2147650057137 : Int) = (-51373198415 : Int) * 1099511627776 * (2147650057137 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082F01LogDown - (1 : Rat)) / (q11EdgeS000G029082F01LogDown + (1 : Rat))) = N3.frac (-51373198415) (2147650057137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082F01LogDown = ((q11EdgeS000G029082F01LogDown - (1 : Rat)) / (q11EdgeS000G029082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082F01LogDown = N3.frac (-51373198415) (2147650057137) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt23 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51373198415 : Int) * 2147650057137 = (-51373198415 : Int) * 2147650057137 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082F01LogDown = q11EdgeS000G029082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082F01LogH0 : Rat := ((695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308 : Rat) / 695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283)
def q11EdgeS000G029082F01LogH1 : Rat := ((50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329 : Rat) / 150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107)
def q11EdgeS000G029082F01LogH2 : Rat := ((32721815909733359504340257065494188565035662761367774914252684185747079328 : Rat) / 163542208008994378207476063089151607325917338985756880238342852293759241015)
def q11EdgeS000G029082F01LogH3 : Rat := ((7094571074178777364112732587605012519759773153687 : Rat) / 49639895302466386700735776991589561598002382438509)
def q11EdgeS000G029082F01LogH4 : Rat := ((170909633995840524032372 : Rat) / 1537466922640186454878923)
def q11EdgeS000G029082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F01LogP1 : Rat := ((2639205515386958512225 : Rat) / 4612400767920559364636769)
def q11EdgeS000G029082F01LogP2 : Rat := ((6965405752448941304230566731933385474450625 : Rat) / 21274240843914165728886761567824097827715306759361)
def q11EdgeS000G029082F01LogP3 : Rat := ((18383137278771293693047703527855528757748504336197714599221390625 : Rat) / 98125324805396626924485637853490964395550403391454128143005711376255544609)
def q11EdgeS000G029082F01LogP4 : Rat := ((48516877296248802189797491192301532803782810879933486179315137698229168334645562890625 : Rat) / 452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321)
def q11EdgeS000G029082F01LogP5 : Rat := ((128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625 : Rat) / 2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849)
def q11EdgeS000G029082F01LogP6 : Rat := ((337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625 : Rat) / 9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881)
theorem q11EdgeS000G029082F01LogH6_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 6 0 = q11EdgeS000G029082F01LogH6 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082F01LogH5_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 5 1 = q11EdgeS000G029082F01LogH5 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2639205515386958512225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4612400767920559364636769 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH6)) = q11EdgeS000G029082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 5 0 q11EdgeS000G029082F01LogH6 q11EdgeS000G029082F01LogH5 q11EdgeS000G029082F01LogH6_exact hBridge32
theorem q11EdgeS000G029082F01LogH4_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 4 2 = q11EdgeS000G029082F01LogH4 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH4 = N3.frac (170909633995840524032372) (1537466922640186454878923) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2639205515386958512225 : Int) * (1 : Int) * (4612400767920559364636769 : Int) = (239927774126087137475 : Int) * 4612400767920559364636769 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH5) = N3.frac (239927774126087137475) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1537466922640186454878923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4612400767920559364636769 + (239927774126087137475 : Int) * 9) * (1537466922640186454878923 : Int) = (170909633995840524032372 : Int) * 9 * 4612400767920559364636769 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH5)) = N3.frac (170909633995840524032372) (1537466922640186454878923) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1537466922640186454878923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1537466922640186454878923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170909633995840524032372 : Int) * 1537466922640186454878923 = (170909633995840524032372 : Int) * 1537466922640186454878923 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH5)) = q11EdgeS000G029082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 4 1 q11EdgeS000G029082F01LogH5 q11EdgeS000G029082F01LogH4 q11EdgeS000G029082F01LogH5_exact hBridge32
theorem q11EdgeS000G029082F01LogH3_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 3 3 = q11EdgeS000G029082F01LogH3 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH3 = N3.frac (7094571074178777364112732587605012519759773153687) (49639895302466386700735776991589561598002382438509) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F01LogH4 = N3.frac (170909633995840524032372) (1537466922640186454878923) := rfl
  have hInt19 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1537466922640186454878923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7091413614638055242962253855941365942571768919787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2639205515386958512225 : Int) * (170909633995840524032372 : Int) * (7091413614638055242962253855941365942571768919787 : Int) = (451065648674588735782675951949511026857747700 : Int) * 4612400767920559364636769 * 1537466922640186454878923 := rfl
  have hBridge23 : ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH4) = N3.frac (451065648674588735782675951949511026857747700) (7091413614638055242962253855941365942571768919787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7091413614638055242962253855941365942571768919787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49639895302466386700735776991589561598002382438509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7091413614638055242962253855941365942571768919787 + (451065648674588735782675951949511026857747700 : Int) * 7) * (49639895302466386700735776991589561598002382438509 : Int) = (7094571074178777364112732587605012519759773153687 : Int) * 7 * 7091413614638055242962253855941365942571768919787 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH4)) = N3.frac (7094571074178777364112732587605012519759773153687) (49639895302466386700735776991589561598002382438509) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49639895302466386700735776991589561598002382438509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49639895302466386700735776991589561598002382438509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7094571074178777364112732587605012519759773153687 : Int) * 49639895302466386700735776991589561598002382438509 = (7094571074178777364112732587605012519759773153687 : Int) * 49639895302466386700735776991589561598002382438509 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH4)) = q11EdgeS000G029082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 3 2 q11EdgeS000G029082F01LogH4 q11EdgeS000G029082F01LogH3 q11EdgeS000G029082F01LogH4_exact hBridge32
theorem q11EdgeS000G029082F01LogH2_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 2 4 = q11EdgeS000G029082F01LogH2 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH2 = N3.frac (32721815909733359504340257065494188565035662761367774914252684185747079328) (163542208008994378207476063089151607325917338985756880238342852293759241015) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F01LogH3 = N3.frac (7094571074178777364112732587605012519759773153687) (49639895302466386700735776991589561598002382438509) := rfl
  have hInt19 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49639895302466386700735776991589561598002382438509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32708441601798875641495212617830321465183467797151376047668570458751848203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2639205515386958512225 : Int) * (7094571074178777364112732587605012519759773153687 : Int) * (32708441601798875641495212617830321465183467797151376047668570458751848203 : Int) = (2674861586896772569008889532773419970438992843279773316822745399046225 : Int) * 4612400767920559364636769 * 49639895302466386700735776991589561598002382438509 := rfl
  have hBridge23 : ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH3) = N3.frac (2674861586896772569008889532773419970438992843279773316822745399046225) (32708441601798875641495212617830321465183467797151376047668570458751848203) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32708441601798875641495212617830321465183467797151376047668570458751848203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163542208008994378207476063089151607325917338985756880238342852293759241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32708441601798875641495212617830321465183467797151376047668570458751848203 + (2674861586896772569008889532773419970438992843279773316822745399046225 : Int) * 5) * (163542208008994378207476063089151607325917338985756880238342852293759241015 : Int) = (32721815909733359504340257065494188565035662761367774914252684185747079328 : Int) * 5 * 32708441601798875641495212617830321465183467797151376047668570458751848203 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH3)) = N3.frac (32721815909733359504340257065494188565035662761367774914252684185747079328) (163542208008994378207476063089151607325917338985756880238342852293759241015) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163542208008994378207476063089151607325917338985756880238342852293759241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163542208008994378207476063089151607325917338985756880238342852293759241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32721815909733359504340257065494188565035662761367774914252684185747079328 : Int) * 163542208008994378207476063089151607325917338985756880238342852293759241015 = (32721815909733359504340257065494188565035662761367774914252684185747079328 : Int) * 163542208008994378207476063089151607325917338985756880238342852293759241015 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH3)) = q11EdgeS000G029082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 2 3 q11EdgeS000G029082F01LogH3 q11EdgeS000G029082F01LogH2 q11EdgeS000G029082F01LogH3_exact hBridge32
theorem q11EdgeS000G029082F01LogH1_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 1 5 = q11EdgeS000G029082F01LogH1 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH1 = N3.frac (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329) (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F01LogH2 = N3.frac (32721815909733359504340257065494188565035662761367774914252684185747079328) (163542208008994378207476063089151607325917338985756880238342852293759241015) := rfl
  have hInt19 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163542208008994378207476063089151607325917338985756880238342852293759241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2639205515386958512225 : Int) * (32721815909733359504340257065494188565035662761367774914252684185747079328 : Int) * (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) = (17271919404489001957012645714804109593105946584598353642636009118690974355565913857380386556960 : Int) * 4612400767920559364636769 * 163542208008994378207476063089151607325917338985756880238342852293759241015 := rfl
  have hBridge23 : ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH2) = N3.frac (17271919404489001957012645714804109593105946584598353642636009118690974355565913857380386556960) (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 + (17271919404489001957012645714804109593105946584598353642636009118690974355565913857380386556960 : Int) * 3) * (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) = (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329 : Int) * 3 * 150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH2)) = N3.frac (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329) (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329 : Int) * 150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 = (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329 : Int) * 150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH2)) = q11EdgeS000G029082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 1 4 q11EdgeS000G029082F01LogH2 q11EdgeS000G029082F01LogH1 q11EdgeS000G029082F01LogH2_exact hBridge32
theorem q11EdgeS000G029082F01LogH0_exact : hsum (q11EdgeS000G029082F01LogY ^ 2) 0 6 = q11EdgeS000G029082F01LogH0 := by
  have hBridge1 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt2 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge6 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge8 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F01LogH0 = N3.frac (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308) (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F01LogH1 = N3.frac (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329) (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107) := rfl
  have hInt19 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2639205515386958512225 : Int) * (50305418973278457271217336503079619370174009778134213195341138108329178972015709000199773226682329 : Int) * (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) = (132766339208128252143643764118852039773722946758317568238439521476319206682103199835529331265655194325423816702537972025 : Int) * 4612400767920559364636769 * 150864441161621904807780971572094445781742711494648844525095506297631463992980429259027178520376107 := rfl
  have hBridge23 : ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH1) = N3.frac (132766339208128252143643764118852039773722946758317568238439521476319206682103199835529331265655194325423816702537972025) (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 + (132766339208128252143643764118852039773722946758317568238439521476319206682103199835529331265655194325423816702537972025 : Int) * 1) * (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) = (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308 : Int) * 1 * 695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH1)) = N3.frac (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308) (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308 : Int) * 695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 = (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308 : Int) * 695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F01LogY ^ 2) * q11EdgeS000G029082F01LogH1)) = q11EdgeS000G029082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 0 5 q11EdgeS000G029082F01LogH1 q11EdgeS000G029082F01LogH0 q11EdgeS000G029082F01LogH1_exact hBridge32
theorem q11EdgeS000G029082F01LogP0_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F01LogP0 := by
  have hBridge1 : q11EdgeS000G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082F01LogP1_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F01LogP1 := by
  have hBridge1 : q11EdgeS000G029082F01LogP1 = N3.frac (2639205515386958512225) (4612400767920559364636769) := rfl
  have hBridge2 : q11EdgeS000G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt4 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge8 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge10 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2639205515386958512225 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 1 * 4612400767920559364636769 := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogP0 * (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2639205515386958512225 : Int) * 4612400767920559364636769 = (2639205515386958512225 : Int) * 4612400767920559364636769 := rfl
  have hBridge19 : (q11EdgeS000G029082F01LogP0 * (q11EdgeS000G029082F01LogY ^ 2)) = q11EdgeS000G029082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 0 q11EdgeS000G029082F01LogP0 q11EdgeS000G029082F01LogP1 q11EdgeS000G029082F01LogP0_exact hBridge19
theorem q11EdgeS000G029082F01LogP2_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F01LogP2 := by
  have hBridge1 : q11EdgeS000G029082F01LogP2 = N3.frac (6965405752448941304230566731933385474450625) (21274240843914165728886761567824097827715306759361) := rfl
  have hBridge2 : q11EdgeS000G029082F01LogP1 = N3.frac (2639205515386958512225) (4612400767920559364636769) := rfl
  have hBridge3 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt4 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge8 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge10 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge9.trans hBridge8
  have hInt11 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21274240843914165728886761567824097827715306759361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2639205515386958512225 : Int) * (2639205515386958512225 : Int) * (21274240843914165728886761567824097827715306759361 : Int) = (6965405752448941304230566731933385474450625 : Int) * 4612400767920559364636769 * 4612400767920559364636769 := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogP1 * (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (6965405752448941304230566731933385474450625) (21274240843914165728886761567824097827715306759361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21274240843914165728886761567824097827715306759361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21274240843914165728886761567824097827715306759361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6965405752448941304230566731933385474450625 : Int) * 21274240843914165728886761567824097827715306759361 = (6965405752448941304230566731933385474450625 : Int) * 21274240843914165728886761567824097827715306759361 := rfl
  have hBridge19 : (q11EdgeS000G029082F01LogP1 * (q11EdgeS000G029082F01LogY ^ 2)) = q11EdgeS000G029082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 1 q11EdgeS000G029082F01LogP1 q11EdgeS000G029082F01LogP2 q11EdgeS000G029082F01LogP1_exact hBridge19
theorem q11EdgeS000G029082F01LogP3_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F01LogP3 := by
  have hBridge1 : q11EdgeS000G029082F01LogP3 = N3.frac (18383137278771293693047703527855528757748504336197714599221390625) (98125324805396626924485637853490964395550403391454128143005711376255544609) := rfl
  have hBridge2 : q11EdgeS000G029082F01LogP2 = N3.frac (6965405752448941304230566731933385474450625) (21274240843914165728886761567824097827715306759361) := rfl
  have hBridge3 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt4 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge8 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge10 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge9.trans hBridge8
  have hInt11 : (21274240843914165728886761567824097827715306759361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98125324805396626924485637853490964395550403391454128143005711376255544609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6965405752448941304230566731933385474450625 : Int) * (2639205515386958512225 : Int) * (98125324805396626924485637853490964395550403391454128143005711376255544609 : Int) = (18383137278771293693047703527855528757748504336197714599221390625 : Int) * 21274240843914165728886761567824097827715306759361 * 4612400767920559364636769 := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogP2 * (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (18383137278771293693047703527855528757748504336197714599221390625) (98125324805396626924485637853490964395550403391454128143005711376255544609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98125324805396626924485637853490964395550403391454128143005711376255544609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98125324805396626924485637853490964395550403391454128143005711376255544609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18383137278771293693047703527855528757748504336197714599221390625 : Int) * 98125324805396626924485637853490964395550403391454128143005711376255544609 = (18383137278771293693047703527855528757748504336197714599221390625 : Int) * 98125324805396626924485637853490964395550403391454128143005711376255544609 := rfl
  have hBridge19 : (q11EdgeS000G029082F01LogP2 * (q11EdgeS000G029082F01LogY ^ 2)) = q11EdgeS000G029082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 2 q11EdgeS000G029082F01LogP2 q11EdgeS000G029082F01LogP3 q11EdgeS000G029082F01LogP2_exact hBridge19
theorem q11EdgeS000G029082F01LogP4_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F01LogP4 := by
  have hBridge1 : q11EdgeS000G029082F01LogP4 = N3.frac (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625) (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321) := rfl
  have hBridge2 : q11EdgeS000G029082F01LogP3 = N3.frac (18383137278771293693047703527855528757748504336197714599221390625) (98125324805396626924485637853490964395550403391454128143005711376255544609) := rfl
  have hBridge3 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt4 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge8 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge10 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge9.trans hBridge8
  have hInt11 : (98125324805396626924485637853490964395550403391454128143005711376255544609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18383137278771293693047703527855528757748504336197714599221390625 : Int) * (2639205515386958512225 : Int) * (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 : Int) = (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625 : Int) * 98125324805396626924485637853490964395550403391454128143005711376255544609 * 4612400767920559364636769 := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogP3 * (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625) (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625 : Int) * 452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 = (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625 : Int) * 452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 := rfl
  have hBridge19 : (q11EdgeS000G029082F01LogP3 * (q11EdgeS000G029082F01LogY ^ 2)) = q11EdgeS000G029082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 3 q11EdgeS000G029082F01LogP3 q11EdgeS000G029082F01LogP4 q11EdgeS000G029082F01LogP3_exact hBridge19
theorem q11EdgeS000G029082F01LogP5_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F01LogP5 := by
  have hBridge1 : q11EdgeS000G029082F01LogP5 = N3.frac (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625) (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849) := rfl
  have hBridge2 : q11EdgeS000G029082F01LogP4 = N3.frac (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625) (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321) := rfl
  have hBridge3 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt4 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge8 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge10 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge9.trans hBridge8
  have hInt11 : (452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48516877296248802189797491192301532803782810879933486179315137698229168334645562890625 : Int) * (2639205515386958512225 : Int) * (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 : Int) = (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625 : Int) * 452593323484865714423342914716283337345228134483946533575286518892894391978941287777081535561128321 * 4612400767920559364636769 := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogP4 * (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625) (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625 : Int) * 2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 = (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625 : Int) * 2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 := rfl
  have hBridge19 : (q11EdgeS000G029082F01LogP4 * (q11EdgeS000G029082F01LogY ^ 2)) = q11EdgeS000G029082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 4 q11EdgeS000G029082F01LogP4 q11EdgeS000G029082F01LogP5 q11EdgeS000G029082F01LogP4_exact hBridge19
theorem q11EdgeS000G029082F01LogP6_exact : (q11EdgeS000G029082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F01LogP6 := by
  have hBridge1 : q11EdgeS000G029082F01LogP6 = N3.frac (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625) (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881) := rfl
  have hBridge2 : q11EdgeS000G029082F01LogP5 = N3.frac (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625) (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849) := rfl
  have hBridge3 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hInt4 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge8 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge10 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge9.trans hBridge8
  have hInt11 : (2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128046010149612146207816932556688490184507549843861288907752395255056212055787705147090369735728920400390625 : Int) * (2639205515386958512225 : Int) * (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 : Int) = (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625 : Int) * 2087541792797312756404301466238493488993215665215027825003074655111624638601685910539188961999135660194642309619871963834849 * 4612400767920559364636769 := rfl
  have hBridge15 : (q11EdgeS000G029082F01LogP5 * (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625) (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625 : Int) * 9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 = (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625 : Int) * 9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 := rfl
  have hBridge19 : (q11EdgeS000G029082F01LogP5 * (q11EdgeS000G029082F01LogY ^ 2)) = q11EdgeS000G029082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01LogY ^ 2) 5 q11EdgeS000G029082F01LogP5 q11EdgeS000G029082F01LogP6 q11EdgeS000G029082F01LogP5_exact hBridge19
def q11EdgeS000G029082F01LogPositive : QI := ⟨((2995881423739 : Rat) / 1099511627776), ((2995881423741 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082F01LogPositive_exact : logPos q11EdgeS000G029082F01LogArgument q11EdgeS000G029082F01LogK = q11EdgeS000G029082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082F01LogArgument q11EdgeS000G029082F01LogK q11EdgeS000G029082F01LogDown q11EdgeS000G029082F01LogUp q11EdgeS000G029082F01LogY q11EdgeS000G029082F01LogH0 q11EdgeS000G029082F01LogP6 q11EdgeS000G029082F01LogPositive
    q11EdgeS000G029082F01LogDown_exact q11EdgeS000G029082F01LogUp_exact q11EdgeS000G029082F01LogY_exact q11EdgeS000G029082F01LogH0_exact q11EdgeS000G029082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01LogDown = N3.frac (1048138429361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082F01LogUp = N3.frac (524069214681) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082F01LogY = N3.frac (-51373198415) (2147650057137) := rfl
  have hBridge7 : q11EdgeS000G029082F01LogH0 = N3.frac (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308) (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283) := rfl
  have hBridge8 : q11EdgeS000G029082F01LogP6 = N3.frac (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625) (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048138429361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048138429360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147650057137 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147650057136 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51373198415 : Int) * 1 < (0 : Int) * 2147650057137 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51373198414 rfl
  have hBridge16 : q11EdgeS000G029082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082F01LogY) = N3.frac (51373198415) (2147650057137) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51373198415) (2147650057137))
  have hInt18 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51373198415 : Int) * (695980030604979047053577465843616681704178944685100925902596657892017865407244073379565183330977541925872860356659859250308 : Int) * (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) = (-35754720205147361071201056288357005150392685259972999560694311069602509444291114560061221769688159877266847677166274615932046033861820 : Int) * 2147650057137 * 695847264265770918801433822079497829664405221738342608334358218370541546200561970179729653999711886731547436539957321278283 := rfl
  have hBridge22 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0) = N3.frac (-35754720205147361071201056288357005150392685259972999560694311069602509444291114560061221769688159877266847677166274615932046033861820) (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35754720205147361071201056288357005150392685259972999560694311069602509444291114560061221769688159877266847677166274615932046033861820 : Int) * (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) = (-71509440410294722142402112576714010300785370519945999121388622139205018888582229120122443539376319754533695354332549231864092067723640 : Int) * 1 * 1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) = N3.frac (-71509440410294722142402112576714010300785370519945999121388622139205018888582229120122443539376319754533695354332549231864092067723640) (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20678819030186813726515706277786944851628105879407409893932769916478626255942601112463383544735287073144109650664618715265294275621687634495892818038231422131697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51373198415 : Int) * (337939736210150844966497950271361329319275036741634659812209043216618948629221100319246509094089923526269775118337482558837890625 : Int) * (20678819030186813726515706277786944851628105879407409893932769916478626255942601112463383544735287073144109650664618715265294275621687634495892818038231422131697 : Int) = (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * 2147650057137 * 9628579368164586579608280156780034704764399670935164433548427200345559709355973272642720492514220795920692866223076580391296394572758847015188962881 := rfl
  have hBridge32 : ((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) = N3.frac (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375) (20678819030186813726515706277786944851628105879407409893932769916478626255942601112463383544735287073144109650664618715265294275621687634495892818038231422131697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147650057137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51373198415 : Int) * (-51373198415 : Int) * (4612400767920559364636769 : Int) = (2639205515386958512225 : Int) * 2147650057137 * 2147650057137 := rfl
  have hBridge37 : (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) = N3.frac (2639205515386958512225) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082F01LogY ^ 2) = (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogY) := pow_two q11EdgeS000G029082F01LogY
  have hBridge39 : (q11EdgeS000G029082F01LogY ^ 2) = N3.frac (2639205515386958512225) (4612400767920559364636769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4612400767920559364636769 - (2639205515386958512225 : Int) * 1) * (4612400767920559364636769 : Int) = (4609761562405172406124544 : Int) * 1 * 4612400767920559364636769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2)) = N3.frac (4609761562405172406124544) (4612400767920559364636769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20678819030186813726515706277786944851628105879407409893932769916478626255942601112463383544735287073144109650664618715265294275621687634495892818038231422131697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4612400767920559364636769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20666986655685505472752526633424771772250190038396463807487661696016157393328327316286815358467334063871532501950088330198026195914766009620047345639854306230272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4609761562405172406124544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * 4612400767920559364636769 * (20666986655685505472752526633424771772250190038396463807487661696016157393328327316286815358467334063871532501950088330198026195914766009620047345639854306230272 : Int) = (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * 20678819030186813726515706277786944851628105879407409893932769916478626255942601112463383544735287073144109650664618715265294275621687634495892818038231422131697 * (4609761562405172406124544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))) = N3.frac (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375) (20666986655685505472752526633424771772250190038396463807487661696016157393328327316286815358467334063871532501950088330198026195914766009620047345639854306230272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20666986655685505472752526633424771772250190038396463807487661696016157393328327316286815358467334063871532501950088330198026195914766009620047345639854306230272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) = (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * 1 * 20666986655685505472752526633424771772250190038396463807487661696016157393328327316286815358467334063871532501950088330198026195914766009620047345639854306230272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2)))) = N3.frac (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375) (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G029082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G029082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524069214681 : Int) * 1099511627776 - (1048138429361 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G029082F01LogUp - q11EdgeS000G029082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048138429361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048138429361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048138429361 : Int) = (1 : Int) * 1099511627776 * (1048138429361 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082F01LogUp - q11EdgeS000G029082F01LogDown) / q11EdgeS000G029082F01LogDown) = N3.frac (1) (1048138429361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71509440410294722142402112576714010300785370519945999121388622139205018888582229120122443539376319754533695354332549231864092067723640 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 - (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * 1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771) * (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) = (-494462204628719656900122585705233797592732598133492373204575343908843279346690306007052142876230244150288510106123763650388688530600814951942876333438812889615 : Int) * 1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) = N3.frac (-494462204628719656900122585705233797592732598133492373204575343908843279346690306007052142876230244150288510106123763650388688530600814951942876333438812889615) (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-494462204628719656900122585705233797592732598133492373204575343908843279346690306007052142876230244150288510106123763650388688530600814951942876333438812889615 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) * (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 : Int) = (13425857952827512259004354272044294152931234688679785288731390909801021329626008976207972026875954299764525913461337712044611664717065635305578580423243247118053181440228963749 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogK : Rat) * L2.lo)) = N3.frac (13425857952827512259004354272044294152931234688679785288731390909801021329626008976207972026875954299764525913461337712044611664717065635305578580423243247118053181440228963749) (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71509440410294722142402112576714010300785370519945999121388622139205018888582229120122443539376319754533695354332549231864092067723640 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 + (17361045120636839495543803226981448663277273346484412469973641816624675073377667853605270754986783545167233621971781596426780866898193359375 : Int) * 1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771) * (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) = (-494462204628719656865400495463960118601644991679529475878020797215874454406743022373802792729474908443077968596150196560054221286657251759089314599642426170865 : Int) * 1494436416859008052117252335546557806035027368001472657252966040083719074735269240518005681571694474120545924265465222626845950827255771 * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) = N3.frac (-494462204628719656865400495463960118601644991679529475878020797215874454406743022373802792729474908443077968596150196560054221286657251759089314599642426170865) (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048138429361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-494462204628719656865400495463960118601644991679529475878020797215874454406743022373802792729474908443077968596150196560054221286657251759089314599642426170865 : Int) * 1048138429361 + (1 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) * (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) = (-494462204618860755561550210469127331649628990559845962570836748151826265466724029434734333855957454360785307892429242028644916782223082050904091920286626799089 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 * 1048138429361 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogUp - q11EdgeS000G029082F01LogDown) / q11EdgeS000G029082F01LogDown)) = N3.frac (-494462204618860755561550210469127331649628990559845962570836748151826265466724029434734333855957454360785307892429242028644916782223082050904091920286626799089) (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-494462204618860755561550210469127331649628990559845962570836748151826265466724029434734333855957454360785307892429242028644916782223082050904091920286626799089 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136) * (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 : Int) = (13425857952832213349521353682934624218128515887582151905065466349174900734406845844477105653721757295647550526331854102725633754080296297442340644787190981049483089568623905371 : Int) * 10333493327842752736376263316712385886125095019198231903743830848008078696664163658143407679233667031935766250975044165099013097957383004810023672819927153115136 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogUp - q11EdgeS000G029082F01LogDown) / q11EdgeS000G029082F01LogDown)) + ((q11EdgeS000G029082F01LogK : Rat) * L2.hi)) = N3.frac (13425857952832213349521353682934624218128515887582151905065466349174900734406845844477105653721757295647550526331854102725633754080296297442340644787190981049483089568623905371) (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995881423739 : Int) * 4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 ≤ (13425857952827512259004354272044294152931234688679785288731390909801021329626008976207972026875954299764525913461337712044611664717065635305578580423243247118053181440228963749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4001814293608849921534995640408472656576985571974193479002039916078106797266716410241430543186919534309891064095604080569818451607255780631180060375366009481619981804685492224 rfl
  have hInt115 : (13425857952827512259004354272044294152931234688679785288731390909801021329626008976207972026875954299764525913461337712044611664717065635305578580423243247118053181440228963749 : Int) * 1099511627776 < ((2995881423739 : Int)+1) * 4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925579299150641396393444127768743818969419752579406786378738800966761050492608454214463774074617555960993569433603227769783588663255372022525380536845958518380018195314507775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogK : Rat) * L2.lo))) = N3.frac (2995881423739) 1099511627776 := root129_rdn_cert (2995881423739 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995881423741 : Int)-1) * 4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 < (13425857952832213349521353682934624218128515887582151905065466349174900734406845844477105653721757295647550526331854102725633754080296297442340644787190981049483089568623905371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4243324387517698270866427275206113755772523071621149375577807805533180511616589256272960783087201027572723065945351439408497059482292346787729643796200294983275850814399184895 rfl
  have hInt119 : (13425857952832213349521353682934624218128515887582151905065466349174900734406845844477105653721757295647550526331854102725633754080296297442340644787190981049483089568623905371 : Int) * 1099511627776 ≤ (2995881423741 : Int) * 4927393592759491317928439768177216475546405324553600265380778717044867847759324864455894317261537090270884633529207308339602040270511152653705440912211968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684069205241793047062012492971102719773882252932450889802970911511687336142735608182933534174336062698161567583855868931104980788218805865975797116011673016724149185600815104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogUp - q11EdgeS000G029082F01LogDown) / q11EdgeS000G029082F01LogDown)) + ((q11EdgeS000G029082F01LogK : Rat) * L2.hi))) = N3.frac (2995881423741) 1099511627776 := root129_rup_cert (2995881423741 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082F01LogPositive.lo = N3.frac (2995881423739) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082F01LogPositive.hi = N3.frac (2995881423741) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995881423739 : Int) * 1099511627776 = (2995881423739 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogK : Rat) * L2.lo))) = q11EdgeS000G029082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995881423741 : Int) * 1099511627776 = (2995881423741 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082F01LogY * q11EdgeS000G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082F01LogY) * q11EdgeS000G029082F01LogP6) / ((1 : Rat) - (q11EdgeS000G029082F01LogY ^ 2))))) + ((q11EdgeS000G029082F01LogUp - q11EdgeS000G029082F01LogDown) / q11EdgeS000G029082F01LogDown)) + ((q11EdgeS000G029082F01LogK : Rat) * L2.hi))) = q11EdgeS000G029082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082F01LogValue : QI := ⟨((2995881423739 : Rat) / 1099511627776), ((2995881423741 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082F01LogValue_exact : logI q11EdgeS000G029082F01LogArgument = q11EdgeS000G029082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082F01LogArgument q11EdgeS000G029082F01LogK q11EdgeS000G029082F01LogPositive q11EdgeS000G029082F01LogValue q11EdgeS000G029082F01LogK_exact q11EdgeS000G029082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01LogArgument = N3.frac (381701193166421249255014429048805168288699081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (381701193166421249255014429048805168288699081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381701193166421249255014429048805168288699080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F01LogPositive.lo = N3.frac (2995881423739) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082F01LogPositive.hi = N3.frac (2995881423741) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082F01LogValue.lo = N3.frac (2995881423739) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082F01LogValue.hi = N3.frac (2995881423741) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2995881423739 : Int) * 1099511627776 = (2995881423739 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082F01LogPositive.lo = q11EdgeS000G029082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995881423741 : Int) * 1099511627776 = (2995881423741 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082F01LogPositive.hi = q11EdgeS000G029082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082F01AtanMagnitude : Rat := ((19535456301089461580509 : Rat) / 259114404550000000000)
def q11EdgeS000G029082F01AtanReduced : Rat := ((259114404550000000000 : Rat) / 19535456301089461580509)
def q11EdgeS000G029082F01AtanRatio : Rat := ((259114404550000000000 : Rat) / 19535456301089461580509)
def q11EdgeS000G029082F01AtanDown : Rat := ((3645925853 : Rat) / 274877906944)
def q11EdgeS000G029082F01AtanUp : Rat := ((14583703413 : Rat) / 1099511627776)
def q11EdgeS000G029082F01AtanIndex : Nat := 0
theorem q11EdgeS000G029082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082F01AtanArgument = q11EdgeS000G029082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082F01AtanArgument = N3.frac (19535456301089461580509) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (19535456301089461580509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535456301089461580509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082F01AtanMagnitude = N3.frac (19535456301089461580509) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19535456301089461580509 : Int) * 259114404550000000000 = (19535456301089461580509 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082F01AtanArgument = q11EdgeS000G029082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082F01AtanMagnitude = q11EdgeS000G029082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G029082F01AtanMagnitude = N3.frac (19535456301089461580509) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (19535456301089461580509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19276341896539461580508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (19535456301089461580509 : Int) = (259114404550000000000 : Int) * 1 * (19535456301089461580509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082F01AtanMagnitude) = N3.frac (259114404550000000000) (19535456301089461580509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082F01AtanReduced = N3.frac (259114404550000000000) (19535456301089461580509) := rfl
  have hInt14 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 19535456301089461580509 = (259114404550000000000 : Int) * 19535456301089461580509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082F01AtanMagnitude) = q11EdgeS000G029082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082F01AtanIndex_exact : atIdx q11EdgeS000G029082F01AtanReduced = q11EdgeS000G029082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G029082F01AtanReduced = N3.frac (259114404550000000000) (19535456301089461580509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19535456301089461580509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19535456301089461580508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 19535456301089461580509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17462541064689461580508 rfl
  have hBridge13 : q11EdgeS000G029082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082F01AtanIndex]
theorem q11EdgeS000G029082F01AtanRatio_exact : (q11EdgeS000G029082F01AtanReduced - (q11EdgeS000G029082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082F01AtanReduced * ((q11EdgeS000G029082F01AtanIndex : Rat) / 4)) = q11EdgeS000G029082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G029082F01AtanReduced = N3.frac (259114404550000000000) (19535456301089461580509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 19535456301089461580509) * (19535456301089461580509 : Int) = (259114404550000000000 : Int) * 19535456301089461580509 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082F01AtanReduced - ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (19535456301089461580509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19535456301089461580509 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082F01AtanReduced * ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082F01AtanReduced * ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (19535456301089461580509 : Int) = (259114404550000000000 : Int) * 19535456301089461580509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F01AtanReduced - ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F01AtanReduced * ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (19535456301089461580509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082F01AtanRatio = N3.frac (259114404550000000000) (19535456301089461580509) := rfl
  have hInt35 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19535456301089461580509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 19535456301089461580509 = (259114404550000000000 : Int) * 19535456301089461580509 := rfl
  have hBridge38 : ((q11EdgeS000G029082F01AtanReduced - ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F01AtanReduced * ((q11EdgeS000G029082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082F01AtanDown_exact : rdn q11EdgeS000G029082F01AtanRatio = q11EdgeS000G029082F01AtanDown := by
  have hBridge1 : q11EdgeS000G029082F01AtanRatio = N3.frac (259114404550000000000) (19535456301089461580509) := rfl
  have hInt2 : 0 < (19535456301089461580509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14583703412 : Int) * 19535456301089461580509 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13804200611887984003292 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((14583703412 : Int)+1) * 19535456301089461580509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5731255689201477577216 rfl
  have hBridge5 : (rdn q11EdgeS000G029082F01AtanRatio) = N3.frac (14583703412) 1099511627776 := root129_rdn_cert (14583703412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583703412 : Int) * 274877906944 = (3645925853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082F01AtanRatio) = q11EdgeS000G029082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082F01AtanUp_exact : rup q11EdgeS000G029082F01AtanRatio = q11EdgeS000G029082F01AtanUp := by
  have hBridge1 : q11EdgeS000G029082F01AtanRatio = N3.frac (259114404550000000000) (19535456301089461580509) := rfl
  have hInt2 : 0 < (19535456301089461580509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14583703413 : Int)-1) * 19535456301089461580509 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13804200611887984003291 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (14583703413 : Int) * 19535456301089461580509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5731255689201477577217 rfl
  have hBridge5 : (rup q11EdgeS000G029082F01AtanRatio) = N3.frac (14583703413) 1099511627776 := root129_rup_cert (14583703413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F01AtanUp = N3.frac (14583703413) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583703413 : Int) * 1099511627776 = (14583703413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082F01AtanRatio) = q11EdgeS000G029082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082F01AtanH0 : Rat := ((8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G029082F01AtanH1 : Rat := ((37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G029082F01AtanH2 : Rat := ((298894329060560413787790584465336904136021601812881083650936317958497853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G029082F01AtanH3 : Rat := ((565112760668118946546944768712161309155685058159 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G029082F01AtanH4 : Rat := ((831016866007127393612015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G029082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F01AtanP1 : Rat := ((13292775325573777609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G029082F01AtanP2 : Rat := ((176697875856183049311234616594589756881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G029082F01AtanP3 : Rat := ((2348805164262368571291777294654527543913181194364071477529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G029082F01AtanP4 : Rat := ((31222139332087076581680154685291500152749352217867906012319764379806686848161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G029082F01AtanP5 : Rat := ((415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G029082F01AtanP6 : Rat := ((5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G029082F01AtanH6_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 6 0 = q11EdgeS000G029082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082F01AtanH5_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 5 1 = q11EdgeS000G029082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13292775325573777609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH6)) = q11EdgeS000G029082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F01AtanDown ^ 2) 5 0 q11EdgeS000G029082F01AtanH6 q11EdgeS000G029082F01AtanH5 q11EdgeS000G029082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_84eac7222576b90e : q11EdgeS000G029082F01AtanH4 = N3.frac (831016866007127393612015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanH4_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 4 2 = q11EdgeS000G029082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH4 = N3.frac (831016866007127393612015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_84eac7222576b90e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13292775325573777609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-13292775325573777609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH5) = N3.frac (-13292775325573777609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-13292775325573777609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831016866007127393612015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH5)) = N3.frac (831016866007127393612015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831016866007127393612015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831016866007127393612015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH5)) = q11EdgeS000G029082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F01AtanDown ^ 2) 4 1 q11EdgeS000G029082F01AtanH5 q11EdgeS000G029082F01AtanH4 q11EdgeS000G029082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_88f0fce85535c20b : q11EdgeS000G029082F01AtanH3 = N3.frac (565112760668118946546944768712161309155685058159) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanH3_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 3 3 = q11EdgeS000G029082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH3 = N3.frac (565112760668118946546944768712161309155685058159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_88f0fce85535c20b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F01AtanH4 = N3.frac (831016866007127393612015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_84eac7222576b90e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13292775325573777609 : Int) * (831016866007127393612015 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-11046520491595193162353598548394978840372135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH4) = N3.frac (-11046520491595193162353598548394978840372135) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-11046520491595193162353598548394978840372135 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565112760668118946546944768712161309155685058159 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH4)) = N3.frac (565112760668118946546944768712161309155685058159) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565112760668118946546944768712161309155685058159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565112760668118946546944768712161309155685058159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH4)) = q11EdgeS000G029082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F01AtanDown ^ 2) 3 2 q11EdgeS000G029082F01AtanH4 q11EdgeS000G029082F01AtanH3 q11EdgeS000G029082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c362a0a8e6b81459 : q11EdgeS000G029082F01AtanH2 = N3.frac (298894329060560413787790584465336904136021601812881083650936317958497853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanH2_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 2 4 = q11EdgeS000G029082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH2 = N3.frac (298894329060560413787790584465336904136021601812881083650936317958497853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c362a0a8e6b81459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F01AtanH3 = N3.frac (565112760668118946546944768712161309155685058159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_88f0fce85535c20b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13292775325573777609 : Int) * (565112760668118946546944768712161309155685058159 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-7511916961176051095455763907352154653411108849756803908102496961831 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH3) = N3.frac (-7511916961176051095455763907352154653411108849756803908102496961831) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-7511916961176051095455763907352154653411108849756803908102496961831 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298894329060560413787790584465336904136021601812881083650936317958497853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH3)) = N3.frac (298894329060560413787790584465336904136021601812881083650936317958497853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298894329060560413787790584465336904136021601812881083650936317958497853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298894329060560413787790584465336904136021601812881083650936317958497853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH3)) = q11EdgeS000G029082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F01AtanDown ^ 2) 2 3 q11EdgeS000G029082F01AtanH3 q11EdgeS000G029082F01AtanH2 q11EdgeS000G029082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcf1ccd17703325a : q11EdgeS000G029082F01AtanH1 = N3.frac (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanH1_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 1 5 = q11EdgeS000G029082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH1 = N3.frac (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dcf1ccd17703325a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F01AtanH2 = N3.frac (298894329060560413787790584465336904136021601812881083650936317958497853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c362a0a8e6b81459
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13292775325573777609 : Int) * (298894329060560413787790584465336904136021601812881083650936317958497853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-3973135162290146772542160037871367832058431944479869621374972174083637865553367884325973477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH2) = N3.frac (-3973135162290146772542160037871367832058431944479869621374972174083637865553367884325973477) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-3973135162290146772542160037871367832058431944479869621374972174083637865553367884325973477 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH2)) = N3.frac (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH2)) = q11EdgeS000G029082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F01AtanDown ^ 2) 1 4 q11EdgeS000G029082F01AtanH2 q11EdgeS000G029082F01AtanH1 q11EdgeS000G029082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6e3f8d20fd3fcd65 : q11EdgeS000G029082F01AtanH0 = N3.frac (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanH0_exact : hsum (-q11EdgeS000G029082F01AtanDown ^ 2) 0 6 = q11EdgeS000G029082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge8 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (-13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F01AtanH0 = N3.frac (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6e3f8d20fd3fcd65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F01AtanH1 = N3.frac (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dcf1ccd17703325a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13292775325573777609 : Int) * (37640451707499012727468334161767437048399077483002022042134500531894882781760908962384857535003 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-500346067700894242227960772957024094984002027162500825482794237351072904306758644786614830549032056695214655147827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH1) = N3.frac (-500346067700894242227960772957024094984002027162500825482794237351072904306758644786614830549032056695214655147827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-500346067700894242227960772957024094984002027162500825482794237351072904306758644786614830549032056695214655147827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH1)) = N3.frac (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F01AtanDown ^ 2)) * q11EdgeS000G029082F01AtanH1)) = q11EdgeS000G029082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F01AtanDown ^ 2) 0 5 q11EdgeS000G029082F01AtanH1 q11EdgeS000G029082F01AtanH0 q11EdgeS000G029082F01AtanH1_exact hBridge33
theorem q11EdgeS000G029082F01AtanP0_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c6aff3dda3a9e1e : q11EdgeS000G029082F01AtanP1 = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanP1_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP1 = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2c6aff3dda3a9e1e
  have hBridge2 : q11EdgeS000G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge10 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13292775325573777609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01AtanP0 * (q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13292775325573777609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (13292775325573777609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F01AtanP0 * (q11EdgeS000G029082F01AtanDown ^ 2)) = q11EdgeS000G029082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01AtanDown ^ 2) 0 q11EdgeS000G029082F01AtanP0 q11EdgeS000G029082F01AtanP1 q11EdgeS000G029082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_033f16fa5cb59400 : q11EdgeS000G029082F01AtanP2 = N3.frac (176697875856183049311234616594589756881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanP2_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP2 = N3.frac (176697875856183049311234616594589756881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_033f16fa5cb59400
  have hBridge2 : q11EdgeS000G029082F01AtanP1 = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2c6aff3dda3a9e1e
  have hBridge3 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge10 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13292775325573777609 : Int) * (13292775325573777609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (176697875856183049311234616594589756881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01AtanP1 * (q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (176697875856183049311234616594589756881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176697875856183049311234616594589756881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (176697875856183049311234616594589756881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F01AtanP1 * (q11EdgeS000G029082F01AtanDown ^ 2)) = q11EdgeS000G029082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01AtanDown ^ 2) 1 q11EdgeS000G029082F01AtanP1 q11EdgeS000G029082F01AtanP2 q11EdgeS000G029082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6b29194a1b0c821 : q11EdgeS000G029082F01AtanP3 = N3.frac (2348805164262368571291777294654527543913181194364071477529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanP3_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP3 = N3.frac (2348805164262368571291777294654527543913181194364071477529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c6b29194a1b0c821
  have hBridge2 : q11EdgeS000G029082F01AtanP2 = N3.frac (176697875856183049311234616594589756881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_033f16fa5cb59400
  have hBridge3 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge10 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176697875856183049311234616594589756881 : Int) * (13292775325573777609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2348805164262368571291777294654527543913181194364071477529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01AtanP2 * (q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (2348805164262368571291777294654527543913181194364071477529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2348805164262368571291777294654527543913181194364071477529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2348805164262368571291777294654527543913181194364071477529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F01AtanP2 * (q11EdgeS000G029082F01AtanDown ^ 2)) = q11EdgeS000G029082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01AtanDown ^ 2) 2 q11EdgeS000G029082F01AtanP2 q11EdgeS000G029082F01AtanP3 q11EdgeS000G029082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68d8909c4066f7bc : q11EdgeS000G029082F01AtanP4 = N3.frac (31222139332087076581680154685291500152749352217867906012319764379806686848161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanP4_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP4 = N3.frac (31222139332087076581680154685291500152749352217867906012319764379806686848161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_68d8909c4066f7bc
  have hBridge2 : q11EdgeS000G029082F01AtanP3 = N3.frac (2348805164262368571291777294654527543913181194364071477529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c6b29194a1b0c821
  have hBridge3 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge10 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2348805164262368571291777294654527543913181194364071477529 : Int) * (13292775325573777609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31222139332087076581680154685291500152749352217867906012319764379806686848161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01AtanP3 * (q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (31222139332087076581680154685291500152749352217867906012319764379806686848161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31222139332087076581680154685291500152749352217867906012319764379806686848161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31222139332087076581680154685291500152749352217867906012319764379806686848161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F01AtanP3 * (q11EdgeS000G029082F01AtanDown ^ 2)) = q11EdgeS000G029082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01AtanDown ^ 2) 3 q11EdgeS000G029082F01AtanP3 q11EdgeS000G029082F01AtanP4 q11EdgeS000G029082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da9e279efb5043e7 : q11EdgeS000G029082F01AtanP5 = N3.frac (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanP5_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP5 = N3.frac (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da9e279efb5043e7
  have hBridge2 : q11EdgeS000G029082F01AtanP4 = N3.frac (31222139332087076581680154685291500152749352217867906012319764379806686848161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_68d8909c4066f7bc
  have hBridge3 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge10 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31222139332087076581680154685291500152749352217867906012319764379806686848161 : Int) * (13292775325573777609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01AtanP4 * (q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F01AtanP4 * (q11EdgeS000G029082F01AtanDown ^ 2)) = q11EdgeS000G029082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01AtanDown ^ 2) 4 q11EdgeS000G029082F01AtanP4 q11EdgeS000G029082F01AtanP5 q11EdgeS000G029082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46451d3370d64c7f : q11EdgeS000G029082F01AtanP6 = N3.frac (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanP6_exact : (q11EdgeS000G029082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G029082F01AtanP6 = N3.frac (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_46451d3370d64c7f
  have hBridge2 : q11EdgeS000G029082F01AtanP5 = N3.frac (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da9e279efb5043e7
  have hBridge3 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3645925853 : Int) * (3645925853 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13292775325573777609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F01AtanDown ^ 2) = (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanDown) := pow_two q11EdgeS000G029082F01AtanDown
  have hBridge10 : (q11EdgeS000G029082F01AtanDown ^ 2) = N3.frac (13292775325573777609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415028883325193636790173087023662326020777024497076183241850404147293814154525411089274564627049 : Int) * (13292775325573777609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F01AtanP5 * (q11EdgeS000G029082F01AtanDown ^ 2)) = N3.frac (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F01AtanP5 * (q11EdgeS000G029082F01AtanDown ^ 2)) = q11EdgeS000G029082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F01AtanDown ^ 2) 5 q11EdgeS000G029082F01AtanP5 q11EdgeS000G029082F01AtanP6 q11EdgeS000G029082F01AtanP5_exact hBridge19
def q11EdgeS000G029082F01AtanSeries : QI := ⟨((30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Rat) / (45045 * 2 ^ 494)), ((30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G029082F01AtanShifted : QI := ⟨((30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Rat) / (45045 * 2 ^ 494)), ((30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G029082F01AtanPositive : QI := ⟨((68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G029082F01AtanValue : QI := ⟨((107032873619 : Rat) / 68719476736), ((856262988953 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fc18c43ee8579dd5 : q11EdgeS000G029082F01AtanSeries.lo = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8deab8a0760bef12 : q11EdgeS000G029082F01AtanSeries.hi = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanSeries_exact : atser q11EdgeS000G029082F01AtanRatio = q11EdgeS000G029082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082F01AtanRatio q11EdgeS000G029082F01AtanDown q11EdgeS000G029082F01AtanUp q11EdgeS000G029082F01AtanH0 q11EdgeS000G029082F01AtanP6 q11EdgeS000G029082F01AtanSeries
    q11EdgeS000G029082F01AtanDown_exact q11EdgeS000G029082F01AtanUp_exact q11EdgeS000G029082F01AtanH0_exact q11EdgeS000G029082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01AtanDown = N3.frac (3645925853) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G029082F01AtanUp = N3.frac (14583703413) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082F01AtanH0 = N3.frac (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6e3f8d20fd3fcd65
  have hBridge7 : q11EdgeS000G029082F01AtanP6 = N3.frac (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_46451d3370d64c7f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3645925853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3645925853 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3645925853 : Int) * (8532496620838978510166951660914394340567597033733010793202069496119613048235557914389615420992965511405490159495672013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (31108850020551970300329112406729079946112288719373297150463461829005180392918156633951859578125731889170642938642364033805252089 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanH0) = N3.frac (31108850020551970300329112406729079946112288719373297150463461829005180392918156633951859578125731889170642938642364033805252089) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3645925853 : Int) * (5516885699665572206311694588046696207029676164409234748680514359501779671945729050119064251729100820002149151945841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) = N3.frac (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) / (13 : Rat)) = N3.frac (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((31108850020551970300329112406729079946112288719373297150463461829005180392918156633951859578125731889170642938642364033805252089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanH0) - ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) / (13 : Rat))) = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((31108850020551970300329112406729079946112288719373297150463461829005180392918156633951859578125731889170642938642364033805252089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (20114156200456703161030057074799634472446536666037507442160244940645274705456792356762229083547228632089335108641366957727373 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (30556737256796046027533098185577908029738635412543970196098174276428555779241219056877152580287735386187729838735543208681684798672016417485504050823797 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanH0) + ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) / (13 : Rat))) = N3.frac (30556737256796046027533098185577908029738635412543970196098174276428555779241219056877152580287735386187729838735543208681684798672016417485504050823797) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14583703413 : Int) * 274877906944 - (3645925853 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G029082F01AtanUp - q11EdgeS000G029082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((30556737256796046027533098185577908029738635412543970196098174276428555779241219056877152580287735386187729838735543208681684798672016417485504050823797 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanH0) + ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F01AtanUp - q11EdgeS000G029082F01AtanDown)) = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082F01AtanSeries.lo = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc18c43ee8579dd5
  have hBridge52 : q11EdgeS000G029082F01AtanSeries.hi = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8deab8a0760bef12
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanH0) - ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) / (13 : Rat))) = q11EdgeS000G029082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanH0) + ((q11EdgeS000G029082F01AtanDown * q11EdgeS000G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F01AtanUp - q11EdgeS000G029082F01AtanDown)) = q11EdgeS000G029082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44076e68e43be642 : q11EdgeS000G029082F01AtanShifted.lo = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb6b27d75428c14a : q11EdgeS000G029082F01AtanShifted.hi = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanShifted_exact : atanS q11EdgeS000G029082F01AtanReduced = q11EdgeS000G029082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082F01AtanReduced q11EdgeS000G029082F01AtanRatio q11EdgeS000G029082F01AtanIndex q11EdgeS000G029082F01AtanSeries q11EdgeS000G029082F01AtanShifted
    q11EdgeS000G029082F01AtanIndex_exact q11EdgeS000G029082F01AtanRatio_exact q11EdgeS000G029082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01AtanSeries.lo = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc18c43ee8579dd5
  have hBridge5 : q11EdgeS000G029082F01AtanSeries.hi = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8deab8a0760bef12
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082F01AtanSeries.lo) = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082F01AtanSeries.hi) = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082F01AtanShifted.lo = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44076e68e43be642
  have hBridge17 : q11EdgeS000G029082F01AtanShifted.hi = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb6b27d75428c14a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082F01AtanSeries.lo) = q11EdgeS000G029082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082F01AtanSeries.hi) = q11EdgeS000G029082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3844607585b51a51 : q11EdgeS000G029082F01AtanPositive.lo = N3.frac (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ca8ec9ebb128791 : q11EdgeS000G029082F01AtanPositive.hi = N3.frac (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F01AtanPositive_exact : atanP q11EdgeS000G029082F01AtanMagnitude = q11EdgeS000G029082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082F01AtanMagnitude q11EdgeS000G029082F01AtanReduced q11EdgeS000G029082F01AtanShifted q11EdgeS000G029082F01AtanPositive
    q11EdgeS000G029082F01AtanReduced_exact q11EdgeS000G029082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01AtanMagnitude = N3.frac (19535456301089461580509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (19535456301089461580509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19276341896539461580508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082F01AtanShifted.lo = N3.frac (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44076e68e43be642
  have hBridge24 : q11EdgeS000G029082F01AtanShifted.hi = N3.frac (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb6b27d75428c14a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (30556737258891434849030417378204742649022805924541395801996429766052858244655100447793505185486345042469424546619354266969957437713044649828604670313077 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F01AtanShifted.hi) = N3.frac (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (30556737256796046027532958794475438864785729474248441834631280221929460139314644886379713908534026570616697476487994226387264419579713532812487000128907 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F01AtanShifted.lo) = N3.frac (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082F01AtanPositive.lo = N3.frac (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3844607585b51a51
  have hBridge46 : q11EdgeS000G029082F01AtanPositive.hi = N3.frac (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ca8ec9ebb128791
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F01AtanShifted.hi) = q11EdgeS000G029082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F01AtanShifted.lo) = q11EdgeS000G029082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082F01AtanValue_exact : atanI q11EdgeS000G029082F01AtanArgument = q11EdgeS000G029082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082F01AtanArgument q11EdgeS000G029082F01AtanMagnitude q11EdgeS000G029082F01AtanPositive q11EdgeS000G029082F01AtanValue
    q11EdgeS000G029082F01AtanMagnitude_exact q11EdgeS000G029082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01AtanArgument = N3.frac (19535456301089461580509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (19535456301089461580509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535456301089461580509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F01AtanPositive.lo = N3.frac (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3844607585b51a51
  have hBridge10 : q11EdgeS000G029082F01AtanPositive.hi = N3.frac (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ca8ec9ebb128791
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712525977904 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36795844479905489937930622763362862884138488618804128089546791770602023465498986469329627024587300747124591315903842496370402796428101554827700939931384978296052645888 rfl
  have hInt13 : (68443446934233879288849753012194896054195424485250895097121611762553092424329844146200202448704167435213543501196769556706015729482080369139315790202055130432501196063 : Int) * 1099511627776 < ((1712525977904 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7147644097901969456626891991647504691625762423803254876219059868874498401731120517645119354317385453154909969209832918731301598719879948804124365668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G029082F01AtanPositive.lo) = N3.frac (1712525977904) 1099511627776 := root129_rdn_cert (1712525977904 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712525977906 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36795844721490296462929591445680811244894863086797539446789409845058102306548175816651135952527688457017575709189919385716320252688909554322253770026226466087675887615 rfl
  have hInt17 : (68443446934273845659108408187470127652472782761584329998647992175025563049358801112096670127257090401938821115501940571489279176347508729983594867105319032396461103841 : Int) * 1099511627776 ≤ (1712525977906 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7147643856317162931627923309329556330869387955809843518976441794418419560681931170323610426376997743261925575923756029385384142459071949309571535573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G029082F01AtanPositive.hi) = N3.frac (1712525977906) 1099511627776 := root129_rup_cert (1712525977906 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082F01AtanValue.lo = N3.frac (107032873619) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G029082F01AtanValue.hi = N3.frac (856262988953) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712525977904 : Int) * 68719476736 = (107032873619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082F01AtanPositive.lo) = q11EdgeS000G029082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712525977906 : Int) * 549755813888 = (856262988953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082F01AtanPositive.hi) = q11EdgeS000G029082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082F01 : EV := ⟨⟨((1644604586403 : Rat) / 1099511627776), ((205575573301 : Rat) / 137438953472)⟩, ⟨((2995881423739 : Rat) / 2199023255552), ((2995881423741 : Rat) / 2199023255552)⟩, ⟨((107032873619 : Rat) / 68719476736), ((856262988953 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G029082F01AtU_exact : edge q11EdgeS000G029082F01U q11EdgeS000G029082Y = q11EdgeS000G029082F01 := by
  refine q11Edge082_exact q11EdgeS000G029082F01U q11EdgeS000G029082Y q11EdgeS000G029082F01LogArgument q11EdgeS000G029082F01AtanArgument q11EdgeS000G029082F01LogValue q11EdgeS000G029082F01AtanValue q11EdgeS000G029082F01
    q11EdgeS000G029082F01LogArgument_exact q11EdgeS000G029082F01AtanArgument_exact q11EdgeS000G029082F01LogValue_exact q11EdgeS000G029082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F01U = N3.frac (19535456301089461580509) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (19535456301089461580509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535456301089461580509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082F01LogValue.lo = N3.frac (2995881423739) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082F01LogValue.hi = N3.frac (2995881423741) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2995881423739 : Int) * (2199023255552 : Int) = (2995881423739 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) = N3.frac (2995881423739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995881423741 : Int) * (2199023255552 : Int) = (2995881423741 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) = N3.frac (2995881423741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082F01AtanValue.lo = N3.frac (107032873619) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G029082F01AtanValue.hi = N3.frac (856262988953) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2995881423739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796858168187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) - (1 : Rat)) = N3.frac (796858168187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19535456301089461580509 : Int) * (796858168187 : Int) * (11000747101936852666446679900160000 : Int) = (15566987922783335087454515563067183 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) - (1 : Rat))) = N3.frac (15566987922783335087454515563067183) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537145854586760384103841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (107032873619 : Int) * (537145854586760384103841792 : Int) = (43333998929785294635078125 : Int) * 1000512120475546241 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.lo) = N3.frac (43333998929785294635078125) (537145854586760384103841792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537145854586760384103841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15566987922783335087454515563067183 : Int) * 537145854586760384103841792 + (43333998929785294635078125 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (16454468220865337921580915563067183 : Int) * 11000747101936852666446679900160000 * 537145854586760384103841792 := rfl
  have hBridge57 : ((q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.lo)) = N3.frac (16454468220865337921580915563067183) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995881423741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796858168189 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) - (1 : Rat)) = N3.frac (796858168189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19535456301089461580509 : Int) * (796858168189 : Int) * (11000747101936852666446679900160000 : Int) = (15566987922822406000056694486228201 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) - (1 : Rat))) = N3.frac (15566987922822406000056694486228201) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (856262988953 : Int) * (4297166836694083072830734336 : Int) = (346671991438687223337734375 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.hi) = N3.frac (346671991438687223337734375) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15566987922822406000056694486228201 : Int) * 4297166836694083072830734336 + (346671991438687223337734375 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (16454468220905445291801294486228201 : Int) * 11000747101936852666446679900160000 * 4297166836694083072830734336 := rfl
  have hBridge77 : ((q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.hi)) = N3.frac (16454468220905445291801294486228201) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1644604586403 : Int) * 11000747101936852666446679900160000 ≤ (16454468220865337921580915563067183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7251925728643397189239834052395008 rfl
  have hInt80 : (16454468220865337921580915563067183 : Int) * 1099511627776 < ((1644604586403 : Int)+1) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3748821373293455477206845847764991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.lo))) = N3.frac (1644604586403) 1099511627776 := root129_rdn_cert (1644604586403 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1644604586408 : Int)-1) * 11000747101936852666446679900160000 < (16454468220905445291801294486228201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7347457237719484175746042980990975 rfl
  have hInt84 : (16454468220905445291801294486228201 : Int) * 1099511627776 ≤ (1644604586408 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3653289864217368490700636919169024 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.hi))) = N3.frac (1644604586408) 1099511627776 := root129_rup_cert (1644604586408 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082F01.g.lo = N3.frac (1644604586403) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1644604586403 : Int) * 1099511627776 = (1644604586403 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.lo))) = q11EdgeS000G029082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082F01.g.hi = N3.frac (205575573301) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1644604586408 : Int) * 137438953472 = (205575573301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F01AtanValue.hi))) = q11EdgeS000G029082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082F01.l.lo = N3.frac (2995881423739) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2995881423739 : Int) * 2199023255552 = (2995881423739 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.lo) = q11EdgeS000G029082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082F01.l.hi = N3.frac (2995881423741) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995881423741 : Int) * 2199023255552 = (2995881423741 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F01LogValue.hi) = q11EdgeS000G029082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082F01.a.lo = N3.frac (107032873619) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107032873619 : Int) * 68719476736 = (107032873619 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G029082F01AtanValue.lo = q11EdgeS000G029082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082F01.a.hi = N3.frac (856262988953) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856262988953 : Int) * 549755813888 = (856262988953 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G029082F01AtanValue.hi = q11EdgeS000G029082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082F01_exact : edge (q11EdgeS000G029082X + frequencyEdge 1) q11EdgeS000G029082Y = q11EdgeS000G029082F01 := by
  rw [q11EdgeS000G029082F01U_exact]
  exact q11EdgeS000G029082F01AtU_exact

end Li2Lean.P0.Q11Data
end
