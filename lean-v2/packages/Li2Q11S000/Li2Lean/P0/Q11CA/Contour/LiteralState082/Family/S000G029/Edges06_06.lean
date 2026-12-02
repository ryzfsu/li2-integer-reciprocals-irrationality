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
def q11EdgeS000G029082P06U : Rat := ((7029054795145133568009 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082P06LogArgument : Rat := ((49474751587798096689981803858873023028224081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082P06AtanArgument : Rat := ((7029054795145133568009 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082P06U_exact : q11EdgeS000G029082X - pinnedEdge 6 = q11EdgeS000G029082P06U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (32 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (7029054795145133568009 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 6) = N3.frac (7029054795145133568009) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P06U = N3.frac (7029054795145133568009) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7029054795145133568009 : Int) * 5002560602377731205000 = (7029054795145133568009 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 6) = q11EdgeS000G029082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P06LogArgument_exact : q11EdgeS000G029082P06U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P06LogArgument := by
  have hBridge1 : q11EdgeS000G029082P06U = N3.frac (7029054795145133568009) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7029054795145133568009 : Int) * (7029054795145133568009 : Int) * (25025612580461848892700651683230752025000000 : Int) = (49407611313152795629279303858873023028224081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082P06U * q11EdgeS000G029082P06U) = N3.frac (49407611313152795629279303858873023028224081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06U ^ 2) = (q11EdgeS000G029082P06U * q11EdgeS000G029082P06U) := pow_two q11EdgeS000G029082P06U
  have hBridge8 : (q11EdgeS000G029082P06U ^ 2) = N3.frac (49407611313152795629279303858873023028224081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49407611313152795629279303858873023028224081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (49474751587798096689981803858873023028224081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P06U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (49474751587798096689981803858873023028224081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P06LogArgument = N3.frac (49474751587798096689981803858873023028224081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49474751587798096689981803858873023028224081 : Int) * 25025612580461848892700651683230752025000000 = (49474751587798096689981803858873023028224081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P06U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P06AtanArgument_exact : q11EdgeS000G029082P06U / q11EdgeS000G029082Y = q11EdgeS000G029082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P06U = N3.frac (7029054795145133568009) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7029054795145133568009 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (7029054795145133568009 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P06U / q11EdgeS000G029082Y) = N3.frac (7029054795145133568009) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P06AtanArgument = N3.frac (7029054795145133568009) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7029054795145133568009 : Int) * 259114404550000000000 = (7029054795145133568009 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P06U / q11EdgeS000G029082Y) = q11EdgeS000G029082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P06LogK : Int := 1
def q11EdgeS000G029082P06LogDown : Rat := ((543423906979 : Rat) / 549755813888)
def q11EdgeS000G029082P06LogUp : Rat := ((1086847813959 : Rat) / 1099511627776)
def q11EdgeS000G029082P06LogY : Rat := ((-6331906909 : Rat) / 1093179720867)
theorem q11EdgeS000G029082P06LogK_exact : logRed q11EdgeS000G029082P06LogArgument = q11EdgeS000G029082P06LogK := by
  have hBridge1 : q11EdgeS000G029082P06LogArgument = N3.frac (49474751587798096689981803858873023028224081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1361964152584728726235544036249911987529679 : Int) * 49474751587798096689981803858873023028224081 + (2692554993567787551837155560095699654093346 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P06LogArgument.num = (49474751587798096689981803858873023028224081 : Int) ∧ q11EdgeS000G029082P06LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-1361964152584728726235544036249911987529679) (2692554993567787551837155560095699654093346) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49474751587798096689981803858873023028224081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49474751587798096689981803858873023028224081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49474751587798096689981803858873023028224081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50051225160923697785401303366461504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49474751587798096689981803858873023028224081 : Int) * 1 * (50051225160923697785401303366461504050000000 : Int) = (49474751587798096689981803858873023028224081 : Int) * 25025612580461848892700651683230752025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P06LogArgument / pow2z (1 : Int)) = N3.frac (49474751587798096689981803858873023028224081) (50051225160923697785401303366461504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50051225160923697785401303366461504050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50051225160923697785401303366461504049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49474751587798096689981803858873023028224081 : Int) * 3 ≤ (4 : Int) * 50051225160923697785401303366461504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51780645880300501071659801889226947115327757 rfl
  have hBridge42 : (q11EdgeS000G029082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50051225160923697785401303366461504050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50051225160923697785401303366461504049999999 rfl
  have hInt45 : (2 : Int) * 50051225160923697785401303366461504050000000 ≤ (49474751587798096689981803858873023028224081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48321804441546894499142804843696060984672243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49474751587798096689981803858873023028224081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G029082P06LogDown_exact : rdn (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK) = q11EdgeS000G029082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogArgument = N3.frac (49474751587798096689981803858873023028224081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50051225160923697785401303366461504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49474751587798096689981803858873023028224081 : Int) * 1 * (50051225160923697785401303366461504050000000 : Int) = (49474751587798096689981803858873023028224081 : Int) * 25025612580461848892700651683230752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK) = N3.frac (49474751587798096689981803858873023028224081) (50051225160923697785401303366461504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50051225160923697785401303366461504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086847813958 : Int) * 50051225160923697785401303366461504050000000 ≤ (49474751587798096689981803858873023028224081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43558169135278423087563880153328560891673856 rfl
  have hInt18 : (49474751587798096689981803858873023028224081 : Int) * 1099511627776 < ((1086847813958 : Int)+1) * 50051225160923697785401303366461504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6493056025645274697837423213132943158326143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK)) = N3.frac (1086847813958) 1099511627776 := root129_rdn_cert (1086847813958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P06LogDown = N3.frac (543423906979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086847813958 : Int) * 549755813888 = (543423906979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK)) = q11EdgeS000G029082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P06LogUp_exact : rup (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK) = q11EdgeS000G029082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogArgument = N3.frac (49474751587798096689981803858873023028224081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50051225160923697785401303366461504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49474751587798096689981803858873023028224081 : Int) * 1 * (50051225160923697785401303366461504050000000 : Int) = (49474751587798096689981803858873023028224081 : Int) * 25025612580461848892700651683230752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK) = N3.frac (49474751587798096689981803858873023028224081) (50051225160923697785401303366461504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50051225160923697785401303366461504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086847813959 : Int)-1) * 50051225160923697785401303366461504050000000 < (49474751587798096689981803858873023028224081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43558169135278423087563880153328560891673855 rfl
  have hInt18 : (49474751587798096689981803858873023028224081 : Int) * 1099511627776 ≤ (1086847813959 : Int) * 50051225160923697785401303366461504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6493056025645274697837423213132943158326144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK)) = N3.frac (1086847813959) 1099511627776 := root129_rup_cert (1086847813959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P06LogUp = N3.frac (1086847813959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086847813959 : Int) * 1099511627776 = (1086847813959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P06LogArgument / pow2z q11EdgeS000G029082P06LogK)) = q11EdgeS000G029082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P06LogY_exact : logCoordinate q11EdgeS000G029082P06LogDown = q11EdgeS000G029082P06LogY := by
  have hBridge1 : q11EdgeS000G029082P06LogDown = N3.frac (543423906979) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((543423906979 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6331906909 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P06LogDown - (1 : Rat)) = N3.frac (-6331906909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((543423906979 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1093179720867 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P06LogDown + (1 : Rat)) = N3.frac (1093179720867) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6331906909 : Int) * 549755813888 * (1093179720867 : Int) = (-6331906909 : Int) * 549755813888 * (1093179720867 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P06LogDown - (1 : Rat)) / (q11EdgeS000G029082P06LogDown + (1 : Rat))) = N3.frac (-6331906909) (1093179720867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P06LogDown = ((q11EdgeS000G029082P06LogDown - (1 : Rat)) / (q11EdgeS000G029082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P06LogDown = N3.frac (-6331906909) (1093179720867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt23 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6331906909 : Int) * 1093179720867 = (-6331906909 : Int) * 1093179720867 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P06LogDown = q11EdgeS000G029082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P06LogH0 : Rat := ((312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476 : Rat) / 312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955)
def q11EdgeS000G029082P06LogH1 : Rat := ((87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041 : Rat) / 261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595)
def q11EdgeS000G029082P06LogH2 : Rat := ((43805564178131330047173952737423541555784515850650995412558921622163435296 : Rat) / 219022572114147791766773754017461928029284990336531310372992281580761090355)
def q11EdgeS000G029082P06LogH3 : Rat := ((5236595519458946504182164963143559032825892896845 : Rat) / 36655212127130612227440131915853306370749684679839)
def q11EdgeS000G029082P06LogH4 : Rat := ((486882287432196687591004 : Rat) / 4381820307754457462516193)
def q11EdgeS000G029082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P06LogP1 : Rat := ((40093045104241934281 : Rat) / 1195041902114852035231689)
def q11EdgeS000G029082P06LogP2 : Rat := ((1607452265730778134896732152644322986961 : Rat) / 1428125147810283593276888256461817131327909792721)
def q11EdgeS000G029082P06LogP3 : Rat := ((64447656192859979091583075325812616288370963419526181910041 : Rat) / 1706669393097255520260574706629573465163259664959984236672667129200735769)
def q11EdgeS000G029082P06LogP4 : Rat := ((2583902786603012161838491962176031904782621423125453203324363051670344976015521 : Rat) / 2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841)
def q11EdgeS000G029082P06LogP5 : Rat := ((103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401 : Rat) / 2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449)
def q11EdgeS000G029082P06LogP6 : Rat := ((4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681 : Rat) / 2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361)
theorem q11EdgeS000G029082P06LogH6_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 6 0 = q11EdgeS000G029082P06LogH6 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P06LogH5_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 5 1 = q11EdgeS000G029082P06LogH5 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40093045104241934281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1195041902114852035231689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH6)) = q11EdgeS000G029082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 5 0 q11EdgeS000G029082P06LogH6 q11EdgeS000G029082P06LogH5 q11EdgeS000G029082P06LogH6_exact hBridge32
theorem q11EdgeS000G029082P06LogH4_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 4 2 = q11EdgeS000G029082P06LogH4 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH4 = N3.frac (486882287432196687591004) (4381820307754457462516193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13145460923263372387548579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40093045104241934281 : Int) * (1 : Int) * (13145460923263372387548579 : Int) = (40093045104241934281 : Int) * 1195041902114852035231689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH5) = N3.frac (40093045104241934281) (13145460923263372387548579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13145460923263372387548579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4381820307754457462516193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13145460923263372387548579 + (40093045104241934281 : Int) * 9) * (4381820307754457462516193 : Int) = (486882287432196687591004 : Int) * 9 * 13145460923263372387548579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH5)) = N3.frac (486882287432196687591004) (4381820307754457462516193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4381820307754457462516193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4381820307754457462516193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (486882287432196687591004 : Int) * 4381820307754457462516193 = (486882287432196687591004 : Int) * 4381820307754457462516193 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH5)) = q11EdgeS000G029082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 4 1 q11EdgeS000G029082P06LogH5 q11EdgeS000G029082P06LogH4 q11EdgeS000G029082P06LogH5_exact hBridge32
theorem q11EdgeS000G029082P06LogH3_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 3 3 = q11EdgeS000G029082P06LogH3 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH3 = N3.frac (5236595519458946504182164963143559032825892896845) (36655212127130612227440131915853306370749684679839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P06LogH4 = N3.frac (486882287432196687591004) (4381820307754457462516193) := rfl
  have hInt19 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4381820307754457462516193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5236458875304373175348590273693329481535669239977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40093045104241934281 : Int) * (486882287432196687591004 : Int) * (5236458875304373175348590273693329481535669239977 : Int) = (19520593510475547653527064318507327174808124 : Int) * 1195041902114852035231689 * 4381820307754457462516193 := rfl
  have hBridge23 : ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH4) = N3.frac (19520593510475547653527064318507327174808124) (5236458875304373175348590273693329481535669239977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5236458875304373175348590273693329481535669239977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36655212127130612227440131915853306370749684679839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5236458875304373175348590273693329481535669239977 + (19520593510475547653527064318507327174808124 : Int) * 7) * (36655212127130612227440131915853306370749684679839 : Int) = (5236595519458946504182164963143559032825892896845 : Int) * 7 * 5236458875304373175348590273693329481535669239977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH4)) = N3.frac (5236595519458946504182164963143559032825892896845) (36655212127130612227440131915853306370749684679839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36655212127130612227440131915853306370749684679839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36655212127130612227440131915853306370749684679839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5236595519458946504182164963143559032825892896845 : Int) * 36655212127130612227440131915853306370749684679839 = (5236595519458946504182164963143559032825892896845 : Int) * 36655212127130612227440131915853306370749684679839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH4)) = q11EdgeS000G029082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 3 2 q11EdgeS000G029082P06LogH4 q11EdgeS000G029082P06LogH3 q11EdgeS000G029082P06LogH4_exact hBridge32
theorem q11EdgeS000G029082P06LogH2_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 2 4 = q11EdgeS000G029082P06LogH2 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH2 = N3.frac (43805564178131330047173952737423541555784515850650995412558921622163435296) (219022572114147791766773754017461928029284990336531310372992281580761090355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P06LogH3 = N3.frac (5236595519458946504182164963143559032825892896845) (36655212127130612227440131915853306370749684679839) := rfl
  have hInt19 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36655212127130612227440131915853306370749684679839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43804514422829558353354750803492385605856998067306262074598456316152218071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40093045104241934281 : Int) * (5236595519458946504182164963143559032825892896845 : Int) * (43804514422829558353354750803492385605856998067306262074598456316152218071 : Int) = (209951060354338763840386786231189985503556668946667592093061202243445 : Int) * 1195041902114852035231689 * 36655212127130612227440131915853306370749684679839 := rfl
  have hBridge23 : ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH3) = N3.frac (209951060354338763840386786231189985503556668946667592093061202243445) (43804514422829558353354750803492385605856998067306262074598456316152218071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43804514422829558353354750803492385605856998067306262074598456316152218071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219022572114147791766773754017461928029284990336531310372992281580761090355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43804514422829558353354750803492385605856998067306262074598456316152218071 + (209951060354338763840386786231189985503556668946667592093061202243445 : Int) * 5) * (219022572114147791766773754017461928029284990336531310372992281580761090355 : Int) = (43805564178131330047173952737423541555784515850650995412558921622163435296 : Int) * 5 * 43804514422829558353354750803492385605856998067306262074598456316152218071 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH3)) = N3.frac (43805564178131330047173952737423541555784515850650995412558921622163435296) (219022572114147791766773754017461928029284990336531310372992281580761090355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219022572114147791766773754017461928029284990336531310372992281580761090355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219022572114147791766773754017461928029284990336531310372992281580761090355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43805564178131330047173952737423541555784515850650995412558921622163435296 : Int) * 219022572114147791766773754017461928029284990336531310372992281580761090355 = (43805564178131330047173952737423541555784515850650995412558921622163435296 : Int) * 219022572114147791766773754017461928029284990336531310372992281580761090355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH3)) = q11EdgeS000G029082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 2 3 q11EdgeS000G029082P06LogH3 q11EdgeS000G029082P06LogH2 q11EdgeS000G029082P06LogH3_exact hBridge32
theorem q11EdgeS000G029082P06LogH1_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 1 5 = q11EdgeS000G029082P06LogH1 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH1 = N3.frac (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041) (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P06LogH2 = N3.frac (43805564178131330047173952737423541555784515850650995412558921622163435296) (219022572114147791766773754017461928029284990336531310372992281580761090355) := rfl
  have hInt19 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (219022572114147791766773754017461928029284990336531310372992281580761090355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40093045104241934281 : Int) * (43805564178131330047173952737423541555784515850650995412558921622163435296 : Int) * (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) = (1756298460410584173690091294094023046684943472423725635071482284612071198454907055166827782176 : Int) * 1195041902114852035231689 * 219022572114147791766773754017461928029284990336531310372992281580761090355 := rfl
  have hBridge23 : ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH2) = N3.frac (1756298460410584173690091294094023046684943472423725635071482284612071198454907055166827782176) (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 + (1756298460410584173690091294094023046684943472423725635071482284612071198454907055166827782176 : Int) * 3) * (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) = (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041 : Int) * 3 * 261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH2)) = N3.frac (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041) (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041 : Int) * 261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 = (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041 : Int) * 261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH2)) = q11EdgeS000G029082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 1 4 q11EdgeS000G029082P06LogH2 q11EdgeS000G029082P06LogH1 q11EdgeS000G029082P06LogH2_exact hBridge32
theorem q11EdgeS000G029082P06LogH0_exact : hsum (q11EdgeS000G029082P06LogY ^ 2) 0 6 = q11EdgeS000G029082P06LogH0 := by
  have hBridge1 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt2 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge6 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge8 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P06LogH0 = N3.frac (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476) (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P06LogH1 = N3.frac (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041) (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595) := rfl
  have hInt19 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40093045104241934281 : Int) * (87248806693586586034525188188105041504663624548658641928627068674027170528960018911473693057202041 : Int) * (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) = (3498070342057252578727115729253290957916949611346398525695864291192515664515881963306796090704946872434066131661067521 : Int) * 1195041902114852035231689 * 261741151185378526351054494290432842444850818815558654608975991575227675373284692013255578688259595 := rfl
  have hBridge23 : ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH1) = N3.frac (3498070342057252578727115729253290957916949611346398525695864291192515664515881963306796090704946872434066131661067521) (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 + (3498070342057252578727115729253290957916949611346398525695864291192515664515881963306796090704946872434066131661067521 : Int) * 1) * (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) = (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476 : Int) * 1 * 312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH1)) = N3.frac (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476) (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476 : Int) * 312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 = (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476 : Int) * 312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P06LogY ^ 2) * q11EdgeS000G029082P06LogH1)) = q11EdgeS000G029082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 0 5 q11EdgeS000G029082P06LogH1 q11EdgeS000G029082P06LogH0 q11EdgeS000G029082P06LogH1_exact hBridge32
theorem q11EdgeS000G029082P06LogP0_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P06LogP0 := by
  have hBridge1 : q11EdgeS000G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P06LogP1_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P06LogP1 := by
  have hBridge1 : q11EdgeS000G029082P06LogP1 = N3.frac (40093045104241934281) (1195041902114852035231689) := rfl
  have hBridge2 : q11EdgeS000G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt4 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge8 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge10 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40093045104241934281 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1 * 1195041902114852035231689 := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogP0 * (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40093045104241934281 : Int) * 1195041902114852035231689 = (40093045104241934281 : Int) * 1195041902114852035231689 := rfl
  have hBridge19 : (q11EdgeS000G029082P06LogP0 * (q11EdgeS000G029082P06LogY ^ 2)) = q11EdgeS000G029082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 0 q11EdgeS000G029082P06LogP0 q11EdgeS000G029082P06LogP1 q11EdgeS000G029082P06LogP0_exact hBridge19
theorem q11EdgeS000G029082P06LogP2_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P06LogP2 := by
  have hBridge1 : q11EdgeS000G029082P06LogP2 = N3.frac (1607452265730778134896732152644322986961) (1428125147810283593276888256461817131327909792721) := rfl
  have hBridge2 : q11EdgeS000G029082P06LogP1 = N3.frac (40093045104241934281) (1195041902114852035231689) := rfl
  have hBridge3 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt4 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge8 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge10 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge9.trans hBridge8
  have hInt11 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1428125147810283593276888256461817131327909792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40093045104241934281 : Int) * (40093045104241934281 : Int) * (1428125147810283593276888256461817131327909792721 : Int) = (1607452265730778134896732152644322986961 : Int) * 1195041902114852035231689 * 1195041902114852035231689 := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogP1 * (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (1607452265730778134896732152644322986961) (1428125147810283593276888256461817131327909792721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1428125147810283593276888256461817131327909792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1428125147810283593276888256461817131327909792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1607452265730778134896732152644322986961 : Int) * 1428125147810283593276888256461817131327909792721 = (1607452265730778134896732152644322986961 : Int) * 1428125147810283593276888256461817131327909792721 := rfl
  have hBridge19 : (q11EdgeS000G029082P06LogP1 * (q11EdgeS000G029082P06LogY ^ 2)) = q11EdgeS000G029082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 1 q11EdgeS000G029082P06LogP1 q11EdgeS000G029082P06LogP2 q11EdgeS000G029082P06LogP1_exact hBridge19
theorem q11EdgeS000G029082P06LogP3_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P06LogP3 := by
  have hBridge1 : q11EdgeS000G029082P06LogP3 = N3.frac (64447656192859979091583075325812616288370963419526181910041) (1706669393097255520260574706629573465163259664959984236672667129200735769) := rfl
  have hBridge2 : q11EdgeS000G029082P06LogP2 = N3.frac (1607452265730778134896732152644322986961) (1428125147810283593276888256461817131327909792721) := rfl
  have hBridge3 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt4 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge8 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge10 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge9.trans hBridge8
  have hInt11 : (1428125147810283593276888256461817131327909792721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1706669393097255520260574706629573465163259664959984236672667129200735769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1607452265730778134896732152644322986961 : Int) * (40093045104241934281 : Int) * (1706669393097255520260574706629573465163259664959984236672667129200735769 : Int) = (64447656192859979091583075325812616288370963419526181910041 : Int) * 1428125147810283593276888256461817131327909792721 * 1195041902114852035231689 := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogP2 * (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (64447656192859979091583075325812616288370963419526181910041) (1706669393097255520260574706629573465163259664959984236672667129200735769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1706669393097255520260574706629573465163259664959984236672667129200735769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1706669393097255520260574706629573465163259664959984236672667129200735769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64447656192859979091583075325812616288370963419526181910041 : Int) * 1706669393097255520260574706629573465163259664959984236672667129200735769 = (64447656192859979091583075325812616288370963419526181910041 : Int) * 1706669393097255520260574706629573465163259664959984236672667129200735769 := rfl
  have hBridge19 : (q11EdgeS000G029082P06LogP2 * (q11EdgeS000G029082P06LogY ^ 2)) = q11EdgeS000G029082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 2 q11EdgeS000G029082P06LogP2 q11EdgeS000G029082P06LogP3 q11EdgeS000G029082P06LogP2_exact hBridge19
theorem q11EdgeS000G029082P06LogP4_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P06LogP4 := by
  have hBridge1 : q11EdgeS000G029082P06LogP4 = N3.frac (2583902786603012161838491962176031904782621423125453203324363051670344976015521) (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841) := rfl
  have hBridge2 : q11EdgeS000G029082P06LogP3 = N3.frac (64447656192859979091583075325812616288370963419526181910041) (1706669393097255520260574706629573465163259664959984236672667129200735769) := rfl
  have hBridge3 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt4 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge8 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge10 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge9.trans hBridge8
  have hInt11 : (1706669393097255520260574706629573465163259664959984236672667129200735769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64447656192859979091583075325812616288370963419526181910041 : Int) * (40093045104241934281 : Int) * (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 : Int) = (2583902786603012161838491962176031904782621423125453203324363051670344976015521 : Int) * 1706669393097255520260574706629573465163259664959984236672667129200735769 * 1195041902114852035231689 := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogP3 * (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (2583902786603012161838491962176031904782621423125453203324363051670344976015521) (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2583902786603012161838491962176031904782621423125453203324363051670344976015521 : Int) * 2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 = (2583902786603012161838491962176031904782621423125453203324363051670344976015521 : Int) * 2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 := rfl
  have hBridge19 : (q11EdgeS000G029082P06LogP3 * (q11EdgeS000G029082P06LogY ^ 2)) = q11EdgeS000G029082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 3 q11EdgeS000G029082P06LogP3 q11EdgeS000G029082P06LogP4 q11EdgeS000G029082P06LogP3_exact hBridge19
theorem q11EdgeS000G029082P06LogP5_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P06LogP5 := by
  have hBridge1 : q11EdgeS000G029082P06LogP5 = N3.frac (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401) (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449) := rfl
  have hBridge2 : q11EdgeS000G029082P06LogP4 = N3.frac (2583902786603012161838491962176031904782621423125453203324363051670344976015521) (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841) := rfl
  have hBridge3 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt4 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge8 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge10 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge9.trans hBridge8
  have hInt11 : (2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2583902786603012161838491962176031904782621423125453203324363051670344976015521 : Int) * (40093045104241934281 : Int) * (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 : Int) = (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401 : Int) * 2039541437808144361177048007457918252817019367393963542407605129157618249661958639064329184583841 * 1195041902114852035231689 := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogP4 * (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401) (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401 : Int) * 2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 = (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401 : Int) * 2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 := rfl
  have hBridge19 : (q11EdgeS000G029082P06LogP4 * (q11EdgeS000G029082P06LogY ^ 2)) = q11EdgeS000G029082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 4 q11EdgeS000G029082P06LogP4 q11EdgeS000G029082P06LogP5 q11EdgeS000G029082P06LogP4_exact hBridge19
theorem q11EdgeS000G029082P06LogP6_exact : (q11EdgeS000G029082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P06LogP6 := by
  have hBridge1 : q11EdgeS000G029082P06LogP6 = N3.frac (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681) (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361) := rfl
  have hBridge2 : q11EdgeS000G029082P06LogP5 = N3.frac (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401) (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449) := rfl
  have hBridge3 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hInt4 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge8 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge10 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge9.trans hBridge8
  have hInt11 : (2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103596530968250988209701901982673760337186011507042107906624023866235650247318912417853461317975401 : Int) * (40093045104241934281 : Int) * (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 : Int) = (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681 : Int) * 2437337479280305033543225045217110931652953846780915754093973852586938038603003825568980875527480664991102131413480537449 * 1195041902114852035231689 := rfl
  have hBridge15 : (q11EdgeS000G029082P06LogP5 * (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681) (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681 : Int) * 2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 = (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681 : Int) * 2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 := rfl
  have hBridge19 : (q11EdgeS000G029082P06LogP5 * (q11EdgeS000G029082P06LogY ^ 2)) = q11EdgeS000G029082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06LogY ^ 2) 5 q11EdgeS000G029082P06LogP5 q11EdgeS000G029082P06LogP6 q11EdgeS000G029082P06LogP5_exact hBridge19
def q11EdgeS000G029082P06LogPositive : QI := ⟨((749386077281 : Rat) / 1099511627776), ((749386077283 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P06LogPositive_exact : logPos q11EdgeS000G029082P06LogArgument q11EdgeS000G029082P06LogK = q11EdgeS000G029082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P06LogArgument q11EdgeS000G029082P06LogK q11EdgeS000G029082P06LogDown q11EdgeS000G029082P06LogUp q11EdgeS000G029082P06LogY q11EdgeS000G029082P06LogH0 q11EdgeS000G029082P06LogP6 q11EdgeS000G029082P06LogPositive
    q11EdgeS000G029082P06LogDown_exact q11EdgeS000G029082P06LogUp_exact q11EdgeS000G029082P06LogY_exact q11EdgeS000G029082P06LogH0_exact q11EdgeS000G029082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06LogDown = N3.frac (543423906979) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G029082P06LogUp = N3.frac (1086847813959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P06LogY = N3.frac (-6331906909) (1093179720867) := rfl
  have hBridge7 : q11EdgeS000G029082P06LogH0 = N3.frac (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476) (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955) := rfl
  have hBridge8 : q11EdgeS000G029082P06LogP6 = N3.frac (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681) (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (543423906979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543423906978 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1093179720867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093179720866 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6331906909 : Int) * 1 < (0 : Int) * 1093179720867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6331906908 rfl
  have hBridge16 : q11EdgeS000G029082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082P06LogY) = N3.frac (6331906909) (1093179720867) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6331906909) (1093179720867))
  have hInt18 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6331906909 : Int) * (312795141244647869890625941251925156186420327286495534840585673612948240803050006829982519155450723620730540930861663373476 : Int) * (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) = (-1980589715948616706632587471747693006007698962323402299454754640356245957800228046519263501389623281903153207747430257637744931745684 : Int) * 1093179720867 * 312791643174305812638047214136195902895462410336884188442059977748657048287385490948019212359360018673858106864730002305955 := rfl
  have hBridge22 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0) = N3.frac (-1980589715948616706632587471747693006007698962323402299454754640356245957800228046519263501389623281903153207747430257637744931745684) (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1980589715948616706632587471747693006007698962323402299454754640356245957800228046519263501389623281903153207747430257637744931745684 : Int) * (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) = (-3961179431897233413265174943495386012015397924646804598909509280712491915600456093038527002779246563806306415494860515275489863491368 : Int) * 1 * 341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) = N3.frac (-3961179431897233413265174943495386012015397924646804598909509280712491915600456093038527002779246563806306415494860515275489863491368) (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3184126892785837295745036328432963985575898103110298645721766721464643499371468189083221778799170615810906027029740275227801340598229050678380504310869439987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6331906909 : Int) * (4153500388753083214518048603245979806596595658454445661184725968052071886409930472860377092737622386982812395016621681 : Int) * (3184126892785837295745036328432963985575898103110298645721766721464643499371468189083221778799170615810906027029740275227801340598229050678380504310869439987 : Int) = (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * 1093179720867 * 2912720417334954488467487109010449500530286443797677017781834396861838122364961670705709771397259586931855967068087534389834315881969250956021361 := rfl
  have hBridge32 : ((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) = N3.frac (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029) (3184126892785837295745036328432963985575898103110298645721766721464643499371468189083221778799170615810906027029740275227801340598229050678380504310869439987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1093179720867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6331906909 : Int) * (-6331906909 : Int) * (1195041902114852035231689 : Int) = (40093045104241934281 : Int) * 1093179720867 * 1093179720867 := rfl
  have hBridge37 : (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) = N3.frac (40093045104241934281) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082P06LogY ^ 2) = (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogY) := pow_two q11EdgeS000G029082P06LogY
  have hBridge39 : (q11EdgeS000G029082P06LogY ^ 2) = N3.frac (40093045104241934281) (1195041902114852035231689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1195041902114852035231689 - (40093045104241934281 : Int) * 1) * (1195041902114852035231689 : Int) = (1195001809069747793297408 : Int) * 1 * 1195041902114852035231689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2)) = N3.frac (1195001809069747793297408) (1195041902114852035231689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3184126892785837295745036328432963985575898103110298645721766721464643499371468189083221778799170615810906027029740275227801340598229050678380504310869439987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1195041902114852035231689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3184020066955793870930995516509672867731684645613028617716160524110796288888611390908957748400482425504270689900752198320472656091414882028554143946940350464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1195001809069747793297408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * 1195041902114852035231689 * (3184020066955793870930995516509672867731684645613028617716160524110796288888611390908957748400482425504270689900752198320472656091414882028554143946940350464 : Int) = (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * 3184126892785837295745036328432963985575898103110298645721766721464643499371468189083221778799170615810906027029740275227801340598229050678380504310869439987 * (1195001809069747793297408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))) = N3.frac (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029) (3184020066955793870930995516509672867731684645613028617716160524110796288888611390908957748400482425504270689900752198320472656091414882028554143946940350464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3184020066955793870930995516509672867731684645613028617716160524110796288888611390908957748400482425504270689900752198320472656091414882028554143946940350464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * (1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 : Int) = (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * 1 * 3184020066955793870930995516509672867731684645613028617716160524110796288888611390908957748400482425504270689900752198320472656091414882028554143946940350464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2)))) = N3.frac (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029) (1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G029082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G029082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G029082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086847813959 : Int) * 549755813888 - (543423906979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G029082P06LogUp - q11EdgeS000G029082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086847813958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (543423906979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1086847813958 : Int) = (1 : Int) * 1099511627776 * (543423906979 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082P06LogUp - q11EdgeS000G029082P06LogDown) / q11EdgeS000G029082P06LogDown) = N3.frac (1) (1086847813958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3961179431897233413265174943495386012015397924646804598909509280712491915600456093038527002779246563806306415494860515275489863491368 : Int) * 1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 - (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * 341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985) * (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) = (-7100424880750604632765561420187218963938388326043620654728172568592328096727557067182536630117973550297719724909326091704357726456500710755023459636888362381 : Int) * 341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 * 1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) = N3.frac (-7100424880750604632765561420187218963938388326043620654728172568592328096727557067182536630117973550297719724909326091704357726456500710755023459636888362381) (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7100424880750604632765561420187218963938388326043620654728172568592328096727557067182536630117973550297719724909326091704357726456500710755023459636888362381 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320) * (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 : Int) = (39839365251413682068239730254849264261602212355147190132114982996726034850649389978253983431975483155481042600560817251737860193132377169495782823546669848254515648891337219 : Int) * 612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogK : Rat) * L2.lo)) = N3.frac (39839365251413682068239730254849264261602212355147190132114982996726034850649389978253983431975483155481042600560817251737860193132377169495782823546669848254515648891337219) (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3961179431897233413265174943495386012015397924646804598909509280712491915600456093038527002779246563806306415494860515275489863491368 : Int) * 1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 + (26299577808079833501058761056091019363863467825647108743820639482380627249323701967314258705850684916369541468256583991763094029 : Int) * 341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985) * (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) = (-7100424880750604632765561399936544051716916530228374641538087658417457870979283334440644228684890568318469210077346888199330340851953780197453785979305960051 : Int) * 341937481174817894086156054453373613648490634812966072555596954077749143130916211391781397773558381708648112772350600448144153231862985 * 1592010033477896935465497758254836433865842322806514308858080262055398144444305695454478874200241212752135344950376099160236328045707441014277071973470175232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) = N3.frac (-7100424880750604632765561399936544051716916530228374641538087658417457870979283334440644228684890568318469210077346888199330340851953780197453785979305960051) (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086847813958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7100424880750604632765561399936544051716916530228374641538087658417457870979283334440644228684890568318469210077346888199330340851953780197453785979305960051 : Int) * 1086847813958 + (1 : Int) * 612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320) * (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) = (-7100424880186658277979337330615981340588736756472365739285043808798058680123163112601549889698423849616926632290980842223253903615188820700059523299777553011 : Int) * 612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 * 1086847813958 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogUp - q11EdgeS000G029082P06LogDown) / q11EdgeS000G029082P06LogDown)) = N3.frac (-7100424880186658277979337330615981340588736756472365739285043808798058680123163112601549889698423849616926632290980842223253903615188820700059523299777553011) (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7100424880186658277979337330615981340588736756472365739285043808798058680123163112601549889698423849616926632290980842223253903615188820700059523299777553011 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320) * (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 : Int) = (39839365251467464183737238108591885487293422930870777830334423271353222334009180289635544236917672123512999030918315241048189242304512206749320471045249653071762722323285501 : Int) * 612923862888990320154216636928112027038349294280508008910360900891328285611057692749974366567092866909572107805894798176690986297597364790496672709786017464320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogUp - q11EdgeS000G029082P06LogDown) / q11EdgeS000G029082P06LogDown)) + ((q11EdgeS000G029082P06LogK : Rat) * L2.hi)) = N3.frac (39839365251467464183737238108591885487293422930870777830334423271353222334009180289635544236917672123512999030918315241048189242304512206749320471045249653071762722323285501) (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749386077281 : Int) * 58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 ≤ (39839365251413682068239730254849264261602212355147190132114982996726034850649389978253983431975483155481042600560817251737860193132377169495782823546669848254515648891337219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11257158811360429963317108566531078114888635062179752727368401961126494665259751730674317409751907045576991501715951792641518318358528722612047208856421454979075408022994944 rfl
  have hInt115 : (39839365251413682068239730254849264261602212355147190132114982996726034850649389978253983431975483155481042600560817251737860193132377169495782823546669848254515648891337219 : Int) * 1099511627776 < ((749386077281 : Int)+1) * 58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47195815783613164716917479763557730616033042935457806105788269647925046244608268589261897663556357392057677592931913328884340207642196526725785500435610545020924591977005055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogK : Rat) * L2.lo))) = N3.frac (749386077281) 1099511627776 := root129_rdn_cert (749386077281 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749386077283 : Int)-1) * 58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 < (39839365251467464183737238108591885487293422930870777830334423271353222334009180289635544236917672123512999030918315241048189242304512206749320471045249653071762722323285501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11938245572288531622976117845193480233794976172488027097163111725730912488565551484245120153849684536225318240315027136548199824277382688935390342416085363312733712889675775 rfl
  have hInt119 : (39839365251467464183737238108591885487293422930870777830334423271353222334009180289635544236917672123512999030918315241048189242304512206749320471045249653071762722323285501 : Int) * 1099511627776 ≤ (749386077283 : Int) * 58452974594973594680234588330088808730921677997637558833156671609051540909868020319936215073308264437634669094647865121525858526000725249337832709292032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46514729022685063057258470484895328497126701825149531735993559883320628421302468835691094919458579901409350854332837984977658701723342560402442366875946636687266287110324224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogUp - q11EdgeS000G029082P06LogDown) / q11EdgeS000G029082P06LogDown)) + ((q11EdgeS000G029082P06LogK : Rat) * L2.hi))) = N3.frac (749386077283) 1099511627776 := root129_rup_cert (749386077283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082P06LogPositive.lo = N3.frac (749386077281) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082P06LogPositive.hi = N3.frac (749386077283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749386077281 : Int) * 1099511627776 = (749386077281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogK : Rat) * L2.lo))) = q11EdgeS000G029082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749386077283 : Int) * 1099511627776 = (749386077283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082P06LogY * q11EdgeS000G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P06LogY) * q11EdgeS000G029082P06LogP6) / ((1 : Rat) - (q11EdgeS000G029082P06LogY ^ 2))))) + ((q11EdgeS000G029082P06LogUp - q11EdgeS000G029082P06LogDown) / q11EdgeS000G029082P06LogDown)) + ((q11EdgeS000G029082P06LogK : Rat) * L2.hi))) = q11EdgeS000G029082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082P06LogValue : QI := ⟨((749386077281 : Rat) / 1099511627776), ((749386077283 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P06LogValue_exact : logI q11EdgeS000G029082P06LogArgument = q11EdgeS000G029082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P06LogArgument q11EdgeS000G029082P06LogK q11EdgeS000G029082P06LogPositive q11EdgeS000G029082P06LogValue q11EdgeS000G029082P06LogK_exact q11EdgeS000G029082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06LogArgument = N3.frac (49474751587798096689981803858873023028224081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (49474751587798096689981803858873023028224081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49474751587798096689981803858873023028224080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P06LogPositive.lo = N3.frac (749386077281) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082P06LogPositive.hi = N3.frac (749386077283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082P06LogValue.lo = N3.frac (749386077281) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082P06LogValue.hi = N3.frac (749386077283) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749386077281 : Int) * 1099511627776 = (749386077281 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082P06LogPositive.lo = q11EdgeS000G029082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749386077283 : Int) * 1099511627776 = (749386077283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082P06LogPositive.hi = q11EdgeS000G029082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P06AtanMagnitude : Rat := ((7029054795145133568009 : Rat) / 259114404550000000000)
def q11EdgeS000G029082P06AtanReduced : Rat := ((259114404550000000000 : Rat) / 7029054795145133568009)
def q11EdgeS000G029082P06AtanRatio : Rat := ((259114404550000000000 : Rat) / 7029054795145133568009)
def q11EdgeS000G029082P06AtanDown : Rat := ((40531665925 : Rat) / 1099511627776)
def q11EdgeS000G029082P06AtanUp : Rat := ((20265832963 : Rat) / 549755813888)
def q11EdgeS000G029082P06AtanIndex : Nat := 0
theorem q11EdgeS000G029082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P06AtanArgument = q11EdgeS000G029082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P06AtanArgument = N3.frac (7029054795145133568009) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (7029054795145133568009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029054795145133568009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P06AtanMagnitude = N3.frac (7029054795145133568009) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029054795145133568009 : Int) * 259114404550000000000 = (7029054795145133568009 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P06AtanArgument = q11EdgeS000G029082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P06AtanMagnitude = q11EdgeS000G029082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P06AtanMagnitude = N3.frac (7029054795145133568009) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (7029054795145133568009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6769940390595133568008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (7029054795145133568009 : Int) = (259114404550000000000 : Int) * 1 * (7029054795145133568009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P06AtanMagnitude) = N3.frac (259114404550000000000) (7029054795145133568009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P06AtanReduced = N3.frac (259114404550000000000) (7029054795145133568009) := rfl
  have hInt14 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 7029054795145133568009 = (259114404550000000000 : Int) * 7029054795145133568009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P06AtanMagnitude) = q11EdgeS000G029082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P06AtanIndex_exact : atIdx q11EdgeS000G029082P06AtanReduced = q11EdgeS000G029082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P06AtanReduced = N3.frac (259114404550000000000) (7029054795145133568009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7029054795145133568009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029054795145133568008 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 7029054795145133568009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4956139558745133568008 rfl
  have hBridge13 : q11EdgeS000G029082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P06AtanIndex]
theorem q11EdgeS000G029082P06AtanRatio_exact : (q11EdgeS000G029082P06AtanReduced - (q11EdgeS000G029082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P06AtanReduced * ((q11EdgeS000G029082P06AtanIndex : Rat) / 4)) = q11EdgeS000G029082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P06AtanReduced = N3.frac (259114404550000000000) (7029054795145133568009) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 7029054795145133568009) * (7029054795145133568009 : Int) = (259114404550000000000 : Int) * 7029054795145133568009 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P06AtanReduced - ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (7029054795145133568009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7029054795145133568009 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P06AtanReduced * ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P06AtanReduced * ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (7029054795145133568009 : Int) = (259114404550000000000 : Int) * 7029054795145133568009 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P06AtanReduced - ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P06AtanReduced * ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (7029054795145133568009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P06AtanRatio = N3.frac (259114404550000000000) (7029054795145133568009) := rfl
  have hInt35 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7029054795145133568009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 7029054795145133568009 = (259114404550000000000 : Int) * 7029054795145133568009 := rfl
  have hBridge38 : ((q11EdgeS000G029082P06AtanReduced - ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P06AtanReduced * ((q11EdgeS000G029082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P06AtanDown_exact : rdn q11EdgeS000G029082P06AtanRatio = q11EdgeS000G029082P06AtanDown := by
  have hBridge1 : q11EdgeS000G029082P06AtanRatio = N3.frac (259114404550000000000) (7029054795145133568009) := rfl
  have hInt2 : 0 < (7029054795145133568009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40531665925 : Int) * 7029054795145133568009 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1637615112755944606675 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((40531665925 : Int)+1) * 7029054795145133568009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5391439682389188961333 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P06AtanRatio) = N3.frac (40531665925) 1099511627776 := root129_rdn_cert (40531665925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40531665925 : Int) * 1099511627776 = (40531665925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P06AtanRatio) = q11EdgeS000G029082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P06AtanUp_exact : rup q11EdgeS000G029082P06AtanRatio = q11EdgeS000G029082P06AtanUp := by
  have hBridge1 : q11EdgeS000G029082P06AtanRatio = N3.frac (259114404550000000000) (7029054795145133568009) := rfl
  have hInt2 : 0 < (7029054795145133568009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40531665926 : Int)-1) * 7029054795145133568009 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1637615112755944606674 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (40531665926 : Int) * 7029054795145133568009 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5391439682389188961334 rfl
  have hBridge5 : (rup q11EdgeS000G029082P06AtanRatio) = N3.frac (40531665926) 1099511627776 := root129_rup_cert (40531665926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P06AtanUp = N3.frac (20265832963) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40531665926 : Int) * 549755813888 = (20265832963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P06AtanRatio) = q11EdgeS000G029082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P06AtanH0 : Rat := ((1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G029082P06AtanH1 : Rat := ((493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G029082P06AtanH2 : Rat := ((1223237786431189252037829613307503442017891017046144419911114229994359782893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G029082P06AtanH3 : Rat := ((144535906841979101326553132973683918980955610433999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G029082P06AtanH4 : Rat := ((13283398672277018666817311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G029082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P06AtanP1 : Rat := ((1642815942655806105625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G029082P06AtanP2 : Rat := ((2698844221444084814793453395675028656640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G029082P06AtanP3 : Rat := ((4433704313732839313896583051730864988598635676215513576416015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G029082P06AtanP4 : Rat := ((7283760131622128313275545333830890771869483412122327220060750089629796801910400390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G029082P06AtanP5 : Rat := ((11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G029082P06AtanP6 : Rat := ((19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G029082P06AtanH6_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 6 0 = q11EdgeS000G029082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P06AtanH5_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 5 1 = q11EdgeS000G029082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1642815942655806105625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH6)) = q11EdgeS000G029082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P06AtanDown ^ 2) 5 0 q11EdgeS000G029082P06AtanH6 q11EdgeS000G029082P06AtanH5 q11EdgeS000G029082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d759cee2491e5de : q11EdgeS000G029082P06AtanH4 = N3.frac (13283398672277018666817311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanH4_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 4 2 = q11EdgeS000G029082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH4 = N3.frac (13283398672277018666817311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d759cee2491e5de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1642815942655806105625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1642815942655806105625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH5) = N3.frac (-1642815942655806105625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1642815942655806105625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283398672277018666817311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH5)) = N3.frac (13283398672277018666817311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283398672277018666817311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283398672277018666817311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH5)) = q11EdgeS000G029082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P06AtanDown ^ 2) 4 1 q11EdgeS000G029082P06AtanH5 q11EdgeS000G029082P06AtanH4 q11EdgeS000G029082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be2bc148209aa429 : q11EdgeS000G029082P06AtanH3 = N3.frac (144535906841979101326553132973683918980955610433999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanH3_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 3 3 = q11EdgeS000G029082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH3 = N3.frac (144535906841979101326553132973683918980955610433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be2bc148209aa429
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P06AtanH4 = N3.frac (13283398672277018666817311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d759cee2491e5de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1642815942655806105625 : Int) * (13283398672277018666817311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21822179111469653658809352175442852140244474375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH4) = N3.frac (-21822179111469653658809352175442852140244474375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21822179111469653658809352175442852140244474375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144535906841979101326553132973683918980955610433999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH4)) = N3.frac (144535906841979101326553132973683918980955610433999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144535906841979101326553132973683918980955610433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144535906841979101326553132973683918980955610433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH4)) = q11EdgeS000G029082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P06AtanDown ^ 2) 3 2 q11EdgeS000G029082P06AtanH4 q11EdgeS000G029082P06AtanH3 q11EdgeS000G029082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_008ff6aec27f389e : q11EdgeS000G029082P06AtanH2 = N3.frac (1223237786431189252037829613307503442017891017046144419911114229994359782893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanH2_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 2 4 = q11EdgeS000G029082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH2 = N3.frac (1223237786431189252037829613307503442017891017046144419911114229994359782893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_008ff6aec27f389e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P06AtanH3 = N3.frac (144535906841979101326553132973683918980955610433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be2bc148209aa429
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1642815942655806105625 : Int) * (144535906841979101326553132973683918980955610433999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-237445892046217672679110941467817890111064697731903613431773500285144375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH3) = N3.frac (-237445892046217672679110941467817890111064697731903613431773500285144375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-237445892046217672679110941467817890111064697731903613431773500285144375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223237786431189252037829613307503442017891017046144419911114229994359782893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH3)) = N3.frac (1223237786431189252037829613307503442017891017046144419911114229994359782893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223237786431189252037829613307503442017891017046144419911114229994359782893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223237786431189252037829613307503442017891017046144419911114229994359782893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH3)) = q11EdgeS000G029082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P06AtanDown ^ 2) 2 3 q11EdgeS000G029082P06AtanH3 q11EdgeS000G029082P06AtanH2 q11EdgeS000G029082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5102517f3383595 : q11EdgeS000G029082P06AtanH1 = N3.frac (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanH1_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 1 5 = q11EdgeS000G029082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH1 = N3.frac (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5102517f3383595
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P06AtanH2 = N3.frac (1223237786431189252037829613307503442017891017046144419911114229994359782893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_008ff6aec27f389e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1642815942655806105625 : Int) * (1223237786431189252037829613307503442017891017046144419911114229994359782893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-401910907441631159647917233247509527329471503984607180425804628592204270649480187028035765214625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH2) = N3.frac (-401910907441631159647917233247509527329471503984607180425804628592204270649480187028035765214625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-401910907441631159647917233247509527329471503984607180425804628592204270649480187028035765214625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH2)) = N3.frac (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH2)) = q11EdgeS000G029082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P06AtanDown ^ 2) 1 4 q11EdgeS000G029082P06AtanH2 q11EdgeS000G029082P06AtanH1 q11EdgeS000G029082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfd10091ad29a669 : q11EdgeS000G029082P06AtanH0 = N3.frac (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanH0_exact : hsum (-q11EdgeS000G029082P06AtanDown ^ 2) 0 6 = q11EdgeS000G029082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge8 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (-1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P06AtanH0 = N3.frac (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfd10091ad29a669
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P06AtanH1 = N3.frac (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5102517f3383595
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1642815942655806105625 : Int) * (493011094390288597873602096891919028945895273160402182677340806778340552384678486868276206317134431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-809926485770552564409595274930001878878999545116192656754350660922976230186835055031049111187871472225587956903710274375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH1) = N3.frac (-809926485770552564409595274930001878878999545116192656754350660922976230186835055031049111187871472225587956903710274375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-809926485770552564409595274930001878878999545116192656754350660922976230186835055031049111187871472225587956903710274375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH1)) = N3.frac (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P06AtanDown ^ 2)) * q11EdgeS000G029082P06AtanH1)) = q11EdgeS000G029082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P06AtanDown ^ 2) 0 5 q11EdgeS000G029082P06AtanH1 q11EdgeS000G029082P06AtanH0 q11EdgeS000G029082P06AtanH1_exact hBridge33
theorem q11EdgeS000G029082P06AtanP0_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f0646ef5585c002 : q11EdgeS000G029082P06AtanP1 = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanP1_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP1 = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f0646ef5585c002
  have hBridge2 : q11EdgeS000G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge10 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1642815942655806105625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06AtanP0 * (q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1642815942655806105625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1642815942655806105625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P06AtanP0 * (q11EdgeS000G029082P06AtanDown ^ 2)) = q11EdgeS000G029082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06AtanDown ^ 2) 0 q11EdgeS000G029082P06AtanP0 q11EdgeS000G029082P06AtanP1 q11EdgeS000G029082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d76ad3203d05e45 : q11EdgeS000G029082P06AtanP2 = N3.frac (2698844221444084814793453395675028656640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanP2_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP2 = N3.frac (2698844221444084814793453395675028656640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d76ad3203d05e45
  have hBridge2 : q11EdgeS000G029082P06AtanP1 = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f0646ef5585c002
  have hBridge3 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge10 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1642815942655806105625 : Int) * (1642815942655806105625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2698844221444084814793453395675028656640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06AtanP1 * (q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (2698844221444084814793453395675028656640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2698844221444084814793453395675028656640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2698844221444084814793453395675028656640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P06AtanP1 * (q11EdgeS000G029082P06AtanDown ^ 2)) = q11EdgeS000G029082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06AtanDown ^ 2) 1 q11EdgeS000G029082P06AtanP1 q11EdgeS000G029082P06AtanP2 q11EdgeS000G029082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e5e81c220c48b0d : q11EdgeS000G029082P06AtanP3 = N3.frac (4433704313732839313896583051730864988598635676215513576416015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanP3_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP3 = N3.frac (4433704313732839313896583051730864988598635676215513576416015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e5e81c220c48b0d
  have hBridge2 : q11EdgeS000G029082P06AtanP2 = N3.frac (2698844221444084814793453395675028656640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d76ad3203d05e45
  have hBridge3 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge10 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2698844221444084814793453395675028656640625 : Int) * (1642815942655806105625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4433704313732839313896583051730864988598635676215513576416015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06AtanP2 * (q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (4433704313732839313896583051730864988598635676215513576416015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4433704313732839313896583051730864988598635676215513576416015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4433704313732839313896583051730864988598635676215513576416015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P06AtanP2 * (q11EdgeS000G029082P06AtanDown ^ 2)) = q11EdgeS000G029082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06AtanDown ^ 2) 2 q11EdgeS000G029082P06AtanP2 q11EdgeS000G029082P06AtanP3 q11EdgeS000G029082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f012eeb5e534779 : q11EdgeS000G029082P06AtanP4 = N3.frac (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanP4_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP4 = N3.frac (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f012eeb5e534779
  have hBridge2 : q11EdgeS000G029082P06AtanP3 = N3.frac (4433704313732839313896583051730864988598635676215513576416015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e5e81c220c48b0d
  have hBridge3 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge10 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4433704313732839313896583051730864988598635676215513576416015625 : Int) * (1642815942655806105625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06AtanP3 * (q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P06AtanP3 * (q11EdgeS000G029082P06AtanDown ^ 2)) = q11EdgeS000G029082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06AtanDown ^ 2) 3 q11EdgeS000G029082P06AtanP3 q11EdgeS000G029082P06AtanP4 q11EdgeS000G029082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_841a7f4499ad176b : q11EdgeS000G029082P06AtanP5 = N3.frac (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanP5_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP5 = N3.frac (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_841a7f4499ad176b
  have hBridge2 : q11EdgeS000G029082P06AtanP4 = N3.frac (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f012eeb5e534779
  have hBridge3 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge10 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7283760131622128313275545333830890771869483412122327220060750089629796801910400390625 : Int) * (1642815942655806105625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06AtanP4 * (q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P06AtanP4 * (q11EdgeS000G029082P06AtanDown ^ 2)) = q11EdgeS000G029082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06AtanDown ^ 2) 4 q11EdgeS000G029082P06AtanP4 q11EdgeS000G029082P06AtanP5 q11EdgeS000G029082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bd502650ba8f1e6 : q11EdgeS000G029082P06AtanP6 = N3.frac (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanP6_exact : (q11EdgeS000G029082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P06AtanP6 = N3.frac (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bd502650ba8f1e6
  have hBridge2 : q11EdgeS000G029082P06AtanP5 = N3.frac (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_841a7f4499ad176b
  have hBridge3 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40531665925 : Int) * (40531665925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1642815942655806105625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P06AtanDown ^ 2) = (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanDown) := pow_two q11EdgeS000G029082P06AtanDown
  have hBridge10 : (q11EdgeS000G029082P06AtanDown ^ 2) = N3.frac (1642815942655806105625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11965877266709585079244381496364384665015649532163591428540822786021731956595508555942716584110260009765625 : Int) * (1642815942655806105625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P06AtanP5 * (q11EdgeS000G029082P06AtanDown ^ 2)) = N3.frac (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P06AtanP5 * (q11EdgeS000G029082P06AtanDown ^ 2)) = q11EdgeS000G029082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P06AtanDown ^ 2) 5 q11EdgeS000G029082P06AtanP5 q11EdgeS000G029082P06AtanP6 q11EdgeS000G029082P06AtanP5_exact hBridge19
def q11EdgeS000G029082P06AtanSeries : QI := ⟨((1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Rat) / (9009 * 2 ^ 520)), ((1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G029082P06AtanShifted : QI := ⟨((1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Rat) / (9009 * 2 ^ 520)), ((1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G029082P06AtanPositive : QI := ⟨((4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G029082P06AtanValue : QI := ⟨((1686595504865 : Rat) / 1099511627776), ((1686595504867 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d2b2b4ad60d6350b : q11EdgeS000G029082P06AtanSeries.lo = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae2c965bc05e99fa : q11EdgeS000G029082P06AtanSeries.hi = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanSeries_exact : atser q11EdgeS000G029082P06AtanRatio = q11EdgeS000G029082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P06AtanRatio q11EdgeS000G029082P06AtanDown q11EdgeS000G029082P06AtanUp q11EdgeS000G029082P06AtanH0 q11EdgeS000G029082P06AtanP6 q11EdgeS000G029082P06AtanSeries
    q11EdgeS000G029082P06AtanDown_exact q11EdgeS000G029082P06AtanUp_exact q11EdgeS000G029082P06AtanH0_exact q11EdgeS000G029082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06AtanDown = N3.frac (40531665925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P06AtanUp = N3.frac (20265832963) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082P06AtanH0 = N3.frac (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfd10091ad29a669
  have hBridge7 : q11EdgeS000G029082P06AtanP6 = N3.frac (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bd502650ba8f1e6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40531665925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40531665925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (40531665925 : Int) * (1788689239028457100067142390923157227031607114885535701734892583421745825827484112823313180711947645712855310220210302635193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (72498554679943894748115710458303161072294478996393627677379109107010395192702822744199538392265815632123709911707802169652789823898525 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanH0) = N3.frac (72498554679943894748115710458303161072294478996393627677379109107010395192702822744199538392265815632123709911707802169652789823898525) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40531665925 : Int) * (19657733941613187623055535684836091015500575934036573050149475545838343484380128222372605642603279443416496806204319000244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) = N3.frac (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) / (13 : Rat)) = N3.frac (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((72498554679943894748115710458303161072294478996393627677379109107010395192702822744199538392265815632123709911707802169652789823898525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanH0) - ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) / (13 : Rat))) = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((72498554679943894748115710458303161072294478996393627677379109107010395192702822744199538392265815632123709911707802169652789823898525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (796760704963999176312031800099692529423163340403465215600516814137876762164295812817870562777766069709977389182902925010025501251220703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1139389870285253375167776126869012256638920926098429998699719163812067350401214253995847738916044119513327596454646375868130757706630321198464444401342239540825 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanH0) + ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) / (13 : Rat))) = N3.frac (1139389870285253375167776126869012256638920926098429998699719163812067350401214253995847738916044119513327596454646375868130757706630321198464444401342239540825) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20265832963 : Int) * 1099511627776 - (40531665925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G029082P06AtanUp - q11EdgeS000G029082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1139389870285253375167776126869012256638920926098429998699719163812067350401214253995847738916044119513327596454646375868130757706630321198464444401342239540825 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanH0) + ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P06AtanUp - q11EdgeS000G029082P06AtanDown)) = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P06AtanSeries.lo = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2b2b4ad60d6350b
  have hBridge52 : q11EdgeS000G029082P06AtanSeries.hi = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae2c965bc05e99fa
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanH0) - ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) / (13 : Rat))) = q11EdgeS000G029082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanH0) + ((q11EdgeS000G029082P06AtanDown * q11EdgeS000G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P06AtanUp - q11EdgeS000G029082P06AtanDown)) = q11EdgeS000G029082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99fee7dc84407425 : q11EdgeS000G029082P06AtanShifted.lo = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_061f2e38b454e259 : q11EdgeS000G029082P06AtanShifted.hi = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanShifted_exact : atanS q11EdgeS000G029082P06AtanReduced = q11EdgeS000G029082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P06AtanReduced q11EdgeS000G029082P06AtanRatio q11EdgeS000G029082P06AtanIndex q11EdgeS000G029082P06AtanSeries q11EdgeS000G029082P06AtanShifted
    q11EdgeS000G029082P06AtanIndex_exact q11EdgeS000G029082P06AtanRatio_exact q11EdgeS000G029082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06AtanSeries.lo = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2b2b4ad60d6350b
  have hBridge5 : q11EdgeS000G029082P06AtanSeries.hi = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae2c965bc05e99fa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P06AtanSeries.lo) = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P06AtanSeries.hi) = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P06AtanShifted.lo = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99fee7dc84407425
  have hBridge17 : q11EdgeS000G029082P06AtanShifted.hi = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_061f2e38b454e259
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P06AtanSeries.lo) = q11EdgeS000G029082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P06AtanSeries.hi) = q11EdgeS000G029082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_72297dcdc99e35d2 : q11EdgeS000G029082P06AtanPositive.lo = N3.frac (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7523cb3ceb5c89d : q11EdgeS000G029082P06AtanPositive.hi = N3.frac (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P06AtanPositive_exact : atanP q11EdgeS000G029082P06AtanMagnitude = q11EdgeS000G029082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P06AtanMagnitude q11EdgeS000G029082P06AtanReduced q11EdgeS000G029082P06AtanShifted q11EdgeS000G029082P06AtanPositive
    q11EdgeS000G029082P06AtanReduced_exact q11EdgeS000G029082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06AtanMagnitude = N3.frac (7029054795145133568009) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (7029054795145133568009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6769940390595133568008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P06AtanShifted.lo = N3.frac (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99fee7dc84407425
  have hBridge24 : q11EdgeS000G029082P06AtanShifted.hi = N3.frac (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_061f2e38b454e259
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1139389870313377207857572900881529066082127561346919119366987888910157495450479227990875007387707957195826595622825256690603509972295412011359152563666607736409 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P06AtanShifted.hi) = N3.frac (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1139389870285253374063465789788909398270444851160256152919214774012864561578897949600750546556330122947758996444662603250102096299126867134569099667150345009575 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P06AtanShifted.lo) = N3.frac (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P06AtanPositive.lo = N3.frac (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72297dcdc99e35d2
  have hBridge46 : q11EdgeS000G029082P06AtanPositive.hi = N3.frac (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7523cb3ceb5c89d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P06AtanShifted.hi) = q11EdgeS000G029082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P06AtanShifted.lo) = q11EdgeS000G029082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P06AtanValue_exact : atanI q11EdgeS000G029082P06AtanArgument = q11EdgeS000G029082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P06AtanArgument q11EdgeS000G029082P06AtanMagnitude q11EdgeS000G029082P06AtanPositive q11EdgeS000G029082P06AtanValue
    q11EdgeS000G029082P06AtanMagnitude_exact q11EdgeS000G029082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06AtanArgument = N3.frac (7029054795145133568009) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (7029054795145133568009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029054795145133568009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P06AtanPositive.lo = N3.frac (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72297dcdc99e35d2
  have hBridge10 : q11EdgeS000G029082P06AtanPositive.hi = N3.frac (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7523cb3ceb5c89d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686595504865 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2561655433068350099376310029745717036612052626675676625222846631448605598448448738709484322138215149797513441313928260594078183696387363379256868243105265600112748749737951232 rfl
  have hInt13 : (4523613910122967801077756710337032989374575264287571766410874423316571704357364293306404893211651439833561008774969516368674994438887850888809140877612083397292011870013186807 : Int) * 1099511627776 < ((1686595504865 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 387342165585284111318572568126267039619920192604520443622650562069201338732522567784853704038191905379720372416590607378125642725800787222486802262163572799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P06AtanPositive.lo) = N3.frac (1686595504865) 1099511627776 := root129_rdn_cert (1686595504865 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686595504867 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2561655565075967450802765996500090478346314704612334264544519759705402499651810001995204377893676198648368969811585420556468266212693170936836126602416350905878453218101428223 rfl
  have hInt17 : (4523613910125649898889333507478385769251032723826410500578328567932199997390455655463237669965978407328716147618978940926835544541740021117951437942511516613110674375371562249 : Int) * 1099511627776 ≤ (1686595504867 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 387342033577666759892116601371893597885658114667862804300977433812404437529161304499133648282730856528864843918933447415735560209494979664907543902852487494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G029082P06AtanPositive.hi) = N3.frac (1686595504867) 1099511627776 := root129_rup_cert (1686595504867 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P06AtanValue.lo = N3.frac (1686595504865) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082P06AtanValue.hi = N3.frac (1686595504867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686595504865 : Int) * 1099511627776 = (1686595504865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P06AtanPositive.lo) = q11EdgeS000G029082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686595504867 : Int) * 1099511627776 = (1686595504867 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P06AtanPositive.hi) = q11EdgeS000G029082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P06 : EV := ⟨⟨((-465538427201 : Rat) / 549755813888), ((-931076854399 : Rat) / 1099511627776)⟩, ⟨((749386077281 : Rat) / 2199023255552), ((749386077283 : Rat) / 2199023255552)⟩, ⟨((1686595504865 : Rat) / 1099511627776), ((1686595504867 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082P06AtU_exact : edge q11EdgeS000G029082P06U q11EdgeS000G029082Y = q11EdgeS000G029082P06 := by
  refine q11Edge082_exact q11EdgeS000G029082P06U q11EdgeS000G029082Y q11EdgeS000G029082P06LogArgument q11EdgeS000G029082P06AtanArgument q11EdgeS000G029082P06LogValue q11EdgeS000G029082P06AtanValue q11EdgeS000G029082P06
    q11EdgeS000G029082P06LogArgument_exact q11EdgeS000G029082P06AtanArgument_exact q11EdgeS000G029082P06LogValue_exact q11EdgeS000G029082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P06U = N3.frac (7029054795145133568009) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (7029054795145133568009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029054795145133568009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P06LogValue.lo = N3.frac (749386077281) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082P06LogValue.hi = N3.frac (749386077283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749386077281 : Int) * (2199023255552 : Int) = (749386077281 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) = N3.frac (749386077281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749386077283 : Int) * (2199023255552 : Int) = (749386077283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) = N3.frac (749386077283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P06AtanValue.lo = N3.frac (1686595504865) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082P06AtanValue.hi = N3.frac (1686595504867) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749386077281 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449637178271 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449637178271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7029054795145133568009 : Int) * (-1449637178271 : Int) * (11000747101936852666446679900160000 : Int) = (-10189579159146433375445969035532439 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189579159146433375445969035532439) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (296356333565109177436602368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1686595504865 : Int) * (296356333565109177436602368 : Int) = (23546400321109973229296875 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.lo) = N3.frac (23546400321109973229296875) (296356333565109177436602368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (296356333565109177436602368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189579159146433375445969035532439 : Int) * 296356333565109177436602368 + (23546400321109973229296875 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-9315536779226831169174469035532439 : Int) * 11000747101936852666446679900160000 * 296356333565109177436602368 := rfl
  have hBridge57 : ((q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.lo)) = N3.frac (-9315536779226831169174469035532439) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749386077283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449637178269 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449637178269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7029054795145133568009 : Int) * (-1449637178269 : Int) * (11000747101936852666446679900160000 : Int) = (-10189579159132375265855678768396421 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189579159132375265855678768396421) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1686595504867 : Int) * (8594333673388166145661468672 : Int) = (682845609312998956163828125 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.hi) = N3.frac (682845609312998956163828125) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189579159132375265855678768396421 : Int) * 8594333673388166145661468672 + (682845609312998956163828125 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-9315536779211736601965978768396421 : Int) * 11000747101936852666446679900160000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.hi)) = N3.frac (-9315536779211736601965978768396421) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-931076854402 : Int) * 11000747101936852666446679900160000 ≤ (-9315536779226831169174469035532439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8392940761947168698791428762894336 rfl
  have hInt80 : (-9315536779226831169174469035532439 : Int) * 1099511627776 < ((-931076854402 : Int)+1) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607806339989683967655251137265663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.lo))) = N3.frac (-931076854402) 1099511627776 := root129_rdn_cert (-931076854402 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-931076854399 : Int)-1) * 11000747101936852666446679900160000 < (-9315536779211736601965978768396421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2988098720054829352074297741410303 rfl
  have hInt84 : (-9315536779211736601965978768396421 : Int) * 1099511627776 ≤ (-931076854399 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8012648381882023314372382158749696 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.hi))) = N3.frac (-931076854399) 1099511627776 := root129_rup_cert (-931076854399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P06.g.lo = N3.frac (-465538427201) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-931076854402 : Int) * 549755813888 = (-465538427201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.lo))) = q11EdgeS000G029082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P06.g.hi = N3.frac (-931076854399) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-931076854399 : Int) * 1099511627776 = (-931076854399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P06AtanValue.hi))) = q11EdgeS000G029082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P06.l.lo = N3.frac (749386077281) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749386077281 : Int) * 2199023255552 = (749386077281 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.lo) = q11EdgeS000G029082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P06.l.hi = N3.frac (749386077283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749386077283 : Int) * 2199023255552 = (749386077283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P06LogValue.hi) = q11EdgeS000G029082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P06.a.lo = N3.frac (1686595504865) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686595504865 : Int) * 1099511627776 = (1686595504865 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082P06AtanValue.lo = q11EdgeS000G029082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P06.a.hi = N3.frac (1686595504867) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686595504867 : Int) * 1099511627776 = (1686595504867 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082P06AtanValue.hi = q11EdgeS000G029082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P06_exact : edge (q11EdgeS000G029082X - pinnedEdge 6) q11EdgeS000G029082Y = q11EdgeS000G029082P06 := by
  rw [q11EdgeS000G029082P06U_exact]
  exact q11EdgeS000G029082P06AtU_exact

end Li2Lean.P0.Q11Data
end
