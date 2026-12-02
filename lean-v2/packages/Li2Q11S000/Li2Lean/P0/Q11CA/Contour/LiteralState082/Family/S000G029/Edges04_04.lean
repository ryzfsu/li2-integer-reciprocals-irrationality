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
def q11EdgeS000G029082P04U : Rat := ((8279694945739566369259 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082P04LogArgument : Rat := ((68620488669150621944340949806048939540209081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082P04AtanArgument : Rat := ((8279694945739566369259 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082P04U_exact : q11EdgeS000G029082X - pinnedEdge 4 = q11EdgeS000G029082P04U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (24 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (8279694945739566369259 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 4) = N3.frac (8279694945739566369259) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P04U = N3.frac (8279694945739566369259) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8279694945739566369259 : Int) * 5002560602377731205000 = (8279694945739566369259 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 4) = q11EdgeS000G029082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P04LogArgument_exact : q11EdgeS000G029082P04U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P04LogArgument := by
  have hBridge1 : q11EdgeS000G029082P04U = N3.frac (8279694945739566369259) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8279694945739566369259 : Int) * (8279694945739566369259 : Int) * (25025612580461848892700651683230752025000000 : Int) = (68553348394505320883638449806048939540209081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082P04U * q11EdgeS000G029082P04U) = N3.frac (68553348394505320883638449806048939540209081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04U ^ 2) = (q11EdgeS000G029082P04U * q11EdgeS000G029082P04U) := pow_two q11EdgeS000G029082P04U
  have hBridge8 : (q11EdgeS000G029082P04U ^ 2) = N3.frac (68553348394505320883638449806048939540209081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68553348394505320883638449806048939540209081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (68620488669150621944340949806048939540209081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P04U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (68620488669150621944340949806048939540209081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P04LogArgument = N3.frac (68620488669150621944340949806048939540209081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68620488669150621944340949806048939540209081 : Int) * 25025612580461848892700651683230752025000000 = (68620488669150621944340949806048939540209081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P04U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P04AtanArgument_exact : q11EdgeS000G029082P04U / q11EdgeS000G029082Y = q11EdgeS000G029082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P04U = N3.frac (8279694945739566369259) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8279694945739566369259 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (8279694945739566369259 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P04U / q11EdgeS000G029082Y) = N3.frac (8279694945739566369259) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P04AtanArgument = N3.frac (8279694945739566369259) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8279694945739566369259 : Int) * 259114404550000000000 = (8279694945739566369259 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P04U / q11EdgeS000G029082Y) = q11EdgeS000G029082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P04LogK : Int := 2
def q11EdgeS000G029082P04LogDown : Rat := ((376859032685 : Rat) / 549755813888)
def q11EdgeS000G029082P04LogUp : Rat := ((753718065371 : Rat) / 1099511627776)
def q11EdgeS000G029082P04LogY : Rat := ((-172896781203 : Rat) / 926614846573)
theorem q11EdgeS000G029082P04LogK_exact : logRed q11EdgeS000G029082P04LogArgument = q11EdgeS000G029082P04LogK := by
  have hBridge1 : q11EdgeS000G029082P04LogArgument = N3.frac (68620488669150621944340949806048939540209081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1177790243623106373560020486032426033914679 : Int) * 68620488669150621944340949806048939540209081 + (3229513036187343328970048973238810843214743 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P04LogArgument.num = (68620488669150621944340949806048939540209081 : Int) ∧ q11EdgeS000G029082P04LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-1177790243623106373560020486032426033914679) (3229513036187343328970048973238810843214743) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68620488669150621944340949806048939540209081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68620488669150621944340949806048939540209081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68620488669150621944340949806048939540209081 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68620488669150621944340949806048939540209081 : Int) * 1 * (50051225160923697785401303366461504050000000 : Int) = (68620488669150621944340949806048939540209081 : Int) * 25025612580461848892700651683230752025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P04LogArgument / pow2z (1 : Int)) = N3.frac (68620488669150621944340949806048939540209081) (50051225160923697785401303366461504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50051225160923697785401303366461504050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50051225160923697785401303366461504049999999 rfl
  have hInt41 : (4 : Int) * 50051225160923697785401303366461504050000000 < (68620488669150621944340949806048939540209081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5656565363757074691417635952300802420627242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68620488669150621944340949806048939540209081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G029082P04LogDown_exact : rdn (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK) = q11EdgeS000G029082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogArgument = N3.frac (68620488669150621944340949806048939540209081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68620488669150621944340949806048939540209081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (68620488669150621944340949806048939540209081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK) = N3.frac (68620488669150621944340949806048939540209081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100102450321847395570802606732923008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753718065370 : Int) * 100102450321847395570802606732923008100000000 ≤ (68620488669150621944340949806048939540209081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23011415346656187891115054681056156687033856 rfl
  have hInt18 : (68620488669150621944340949806048939540209081 : Int) * 1099511627776 < ((753718065370 : Int)+1) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77091034975191207679687552051866851412966143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK)) = N3.frac (753718065370) 1099511627776 := root129_rdn_cert (753718065370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P04LogDown = N3.frac (376859032685) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753718065370 : Int) * 549755813888 = (376859032685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK)) = q11EdgeS000G029082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P04LogUp_exact : rup (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK) = q11EdgeS000G029082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogArgument = N3.frac (68620488669150621944340949806048939540209081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68620488669150621944340949806048939540209081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (68620488669150621944340949806048939540209081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK) = N3.frac (68620488669150621944340949806048939540209081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100102450321847395570802606732923008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753718065371 : Int)-1) * 100102450321847395570802606732923008100000000 < (68620488669150621944340949806048939540209081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23011415346656187891115054681056156687033855 rfl
  have hInt18 : (68620488669150621944340949806048939540209081 : Int) * 1099511627776 ≤ (753718065371 : Int) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77091034975191207679687552051866851412966144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK)) = N3.frac (753718065371) 1099511627776 := root129_rup_cert (753718065371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P04LogUp = N3.frac (753718065371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753718065371 : Int) * 1099511627776 = (753718065371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P04LogArgument / pow2z q11EdgeS000G029082P04LogK)) = q11EdgeS000G029082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P04LogY_exact : logCoordinate q11EdgeS000G029082P04LogDown = q11EdgeS000G029082P04LogY := by
  have hBridge1 : q11EdgeS000G029082P04LogDown = N3.frac (376859032685) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376859032685 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172896781203 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P04LogDown - (1 : Rat)) = N3.frac (-172896781203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376859032685 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926614846573 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P04LogDown + (1 : Rat)) = N3.frac (926614846573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172896781203 : Int) * 549755813888 * (926614846573 : Int) = (-172896781203 : Int) * 549755813888 * (926614846573 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P04LogDown - (1 : Rat)) / (q11EdgeS000G029082P04LogDown + (1 : Rat))) = N3.frac (-172896781203) (926614846573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P04LogDown = ((q11EdgeS000G029082P04LogDown - (1 : Rat)) / (q11EdgeS000G029082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P04LogDown = N3.frac (-172896781203) (926614846573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt23 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172896781203 : Int) * 926614846573 = (-172896781203 : Int) * 926614846573 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P04LogDown = q11EdgeS000G029082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P04LogH0 : Rat := ((181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108 : Rat) / 179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865)
def q11EdgeS000G029082P04LogH1 : Rat := ((213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281 : Rat) / 627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555)
def q11EdgeS000G029082P04LogH2 : Rat := ((49985924674352432274856307380403651620777892837030957859402055830083486048 : Rat) / 243700407636135882637441861154433335992070283732511417706334564686316966265)
def q11EdgeS000G029082P04LogH3 : Rat := ((8335267596572905703171113717930363413023038090151 : Rat) / 56765928073491481459801894304045898904329756438557)
def q11EdgeS000G029082P04LogH4 : Rat := ((9713805485337770115432500 : Rat) / 85002892315060928654588571)
def q11EdgeS000G029082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P04LogP1 : Rat := ((29893296950358054127209 : Rat) / 858615073889504329844329)
def q11EdgeS000G029082P04LogP2 : Rat := ((893609202562286139197791626183111398754129681 : Rat) / 737219845110278979997427198753842842913373460241)
def q11EdgeS000G029082P04LogP3 : Rat := ((26712925249767080892997989715745327682020301336838702022914856590329 : Rat) / 632988071782171123733615223777748924654728009694834851185284583600823289)
def q11EdgeS000G029082P04LogP4 : Rat := ((798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761 : Rat) / 543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081)
def q11EdgeS000G029082P04LogP5 : Rat := ((23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049 : Rat) / 466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649)
def q11EdgeS000G029082P04LogP6 : Rat := ((713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241 : Rat) / 400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521)
theorem q11EdgeS000G029082P04LogH6_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 6 0 = q11EdgeS000G029082P04LogH6 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P04LogH5_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 5 1 = q11EdgeS000G029082P04LogH5 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29893296950358054127209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858615073889504329844329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH6)) = q11EdgeS000G029082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 5 0 q11EdgeS000G029082P04LogH6 q11EdgeS000G029082P04LogH5 q11EdgeS000G029082P04LogH6_exact hBridge32
theorem q11EdgeS000G029082P04LogH4_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 4 2 = q11EdgeS000G029082P04LogH4 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH4 = N3.frac (9713805485337770115432500) (85002892315060928654588571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9444765812784547628287619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29893296950358054127209 : Int) * (1 : Int) * (9444765812784547628287619 : Int) = (29893296950358054127209 : Int) * 858615073889504329844329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH5) = N3.frac (29893296950358054127209) (9444765812784547628287619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9444765812784547628287619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85002892315060928654588571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9444765812784547628287619 + (29893296950358054127209 : Int) * 9) * (85002892315060928654588571 : Int) = (9713805485337770115432500 : Int) * 9 * 9444765812784547628287619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH5)) = N3.frac (9713805485337770115432500) (85002892315060928654588571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85002892315060928654588571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85002892315060928654588571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9713805485337770115432500 : Int) * 85002892315060928654588571 = (9713805485337770115432500 : Int) * 85002892315060928654588571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH5)) = q11EdgeS000G029082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 4 1 q11EdgeS000G029082P04LogH5 q11EdgeS000G029082P04LogH4 q11EdgeS000G029082P04LogH5_exact hBridge32
theorem q11EdgeS000G029082P04LogH3_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 3 3 = q11EdgeS000G029082P04LogH3 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH3 = N3.frac (8335267596572905703171113717930363413023038090151) (56765928073491481459801894304045898904329756438557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P04LogH4 = N3.frac (9713805485337770115432500) (85002892315060928654588571) := rfl
  have hInt19 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85002892315060928654588571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8109418296213068779971699186292271272047108062651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29893296950358054127209 : Int) * (9713805485337770115432500 : Int) * (8109418296213068779971699186292271272047108062651 : Int) = (32264185765690989028487790234013162996561432500 : Int) * 858615073889504329844329 * 85002892315060928654588571 := rfl
  have hBridge23 : ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH4) = N3.frac (32264185765690989028487790234013162996561432500) (8109418296213068779971699186292271272047108062651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8109418296213068779971699186292271272047108062651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56765928073491481459801894304045898904329756438557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8109418296213068779971699186292271272047108062651 + (32264185765690989028487790234013162996561432500 : Int) * 7) * (56765928073491481459801894304045898904329756438557 : Int) = (8335267596572905703171113717930363413023038090151 : Int) * 7 * 8109418296213068779971699186292271272047108062651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH4)) = N3.frac (8335267596572905703171113717930363413023038090151) (56765928073491481459801894304045898904329756438557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56765928073491481459801894304045898904329756438557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56765928073491481459801894304045898904329756438557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8335267596572905703171113717930363413023038090151 : Int) * 56765928073491481459801894304045898904329756438557 = (8335267596572905703171113717930363413023038090151 : Int) * 56765928073491481459801894304045898904329756438557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH4)) = q11EdgeS000G029082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 3 2 q11EdgeS000G029082P04LogH4 q11EdgeS000G029082P04LogH3 q11EdgeS000G029082P04LogH4_exact hBridge32
theorem q11EdgeS000G029082P04LogH2_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 2 4 = q11EdgeS000G029082P04LogH2 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH2 = N3.frac (49985924674352432274856307380403651620777892837030957859402055830083486048) (243700407636135882637441861154433335992070283732511417706334564686316966265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P04LogH3 = N3.frac (8335267596572905703171113717930363413023038090151) (56765928073491481459801894304045898904329756438557) := rfl
  have hInt19 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56765928073491481459801894304045898904329756438557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48740081527227176527488372230886667198414056746502283541266912937263393253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29893296950358054127209 : Int) * (8335267596572905703171113717930363413023038090151 : Int) * (48740081527227176527488372230886667198414056746502283541266912937263393253 : Int) = (249168629425051149473587029903396884472767218105734863627028578564018559 : Int) * 858615073889504329844329 * 56765928073491481459801894304045898904329756438557 := rfl
  have hBridge23 : ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH3) = N3.frac (249168629425051149473587029903396884472767218105734863627028578564018559) (48740081527227176527488372230886667198414056746502283541266912937263393253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48740081527227176527488372230886667198414056746502283541266912937263393253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243700407636135882637441861154433335992070283732511417706334564686316966265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48740081527227176527488372230886667198414056746502283541266912937263393253 + (249168629425051149473587029903396884472767218105734863627028578564018559 : Int) * 5) * (243700407636135882637441861154433335992070283732511417706334564686316966265 : Int) = (49985924674352432274856307380403651620777892837030957859402055830083486048 : Int) * 5 * 48740081527227176527488372230886667198414056746502283541266912937263393253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH3)) = N3.frac (49985924674352432274856307380403651620777892837030957859402055830083486048) (243700407636135882637441861154433335992070283732511417706334564686316966265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243700407636135882637441861154433335992070283732511417706334564686316966265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243700407636135882637441861154433335992070283732511417706334564686316966265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49985924674352432274856307380403651620777892837030957859402055830083486048 : Int) * 243700407636135882637441861154433335992070283732511417706334564686316966265 = (49985924674352432274856307380403651620777892837030957859402055830083486048 : Int) * 243700407636135882637441861154433335992070283732511417706334564686316966265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH3)) = q11EdgeS000G029082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 2 3 q11EdgeS000G029082P04LogH3 q11EdgeS000G029082P04LogH2 q11EdgeS000G029082P04LogH3_exact hBridge32
theorem q11EdgeS000G029082P04LogH1_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 1 5 = q11EdgeS000G029082P04LogH1 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH1 = N3.frac (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281) (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P04LogH2 = N3.frac (49985924674352432274856307380403651620777892837030957859402055830083486048) (243700407636135882637441861154433335992070283732511417706334564686316966265) := rfl
  have hInt19 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243700407636135882637441861154433335992070283732511417706334564686316966265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209244843509403136085837422065621089690538993181640574584433839505864742902142737570897778994561185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29893296950358054127209 : Int) * (49985924674352432274856307380403651620777892837030957859402055830083486048 : Int) * (209244843509403136085837422065621089690538993181640574584433839505864742902142737570897778994561185 : Int) = (1494244089628646973579053692788322926299241395203838506303447256860425853758906786202520768680032 : Int) * 858615073889504329844329 * 243700407636135882637441861154433335992070283732511417706334564686316966265 := rfl
  have hBridge23 : ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH2) = N3.frac (1494244089628646973579053692788322926299241395203838506303447256860425853758906786202520768680032) (209244843509403136085837422065621089690538993181640574584433839505864742902142737570897778994561185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209244843509403136085837422065621089690538993181640574584433839505864742902142737570897778994561185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209244843509403136085837422065621089690538993181640574584433839505864742902142737570897778994561185 + (1494244089628646973579053692788322926299241395203838506303447256860425853758906786202520768680032 : Int) * 3) * (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 : Int) = (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281 : Int) * 3 * 209244843509403136085837422065621089690538993181640574584433839505864742902142737570897778994561185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH2)) = N3.frac (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281) (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281 : Int) * 627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 = (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281 : Int) * 627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH2)) = q11EdgeS000G029082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 1 4 q11EdgeS000G029082P04LogH2 q11EdgeS000G029082P04LogH1 q11EdgeS000G029082P04LogH2_exact hBridge32
theorem q11EdgeS000G029082P04LogH0_exact : hsum (q11EdgeS000G029082P04LogY ^ 2) 0 6 = q11EdgeS000G029082P04LogH0 := by
  have hBridge1 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt2 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge6 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge8 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P04LogH0 = N3.frac (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108) (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P04LogH1 = N3.frac (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281) (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555) := rfl
  have hInt19 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29893296950358054127209 : Int) * (213727575778289077006574583143986058469436717367252090103344181276446020463419457929505341300601281 : Int) * (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) = (2129673963073516260834913940201509035069772407611675713735404419464021619265947009233722113943530078570627800858454118243 : Int) * 858615073889504329844329 * 627734530528209408257512266196863269071616979544921723753301518517594228706428212712693336983683555 := rfl
  have hBridge23 : ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH1) = N3.frac (2129673963073516260834913940201509035069772407611675713735404419464021619265947009233722113943530078570627800858454118243) (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 + (2129673963073516260834913940201509035069772407611675713735404419464021619265947009233722113943530078570627800858454118243 : Int) * 1) * (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) = (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108 : Int) * 1 * 179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH1)) = N3.frac (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108) (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108 : Int) * 179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 = (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108 : Int) * 179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P04LogY ^ 2) * q11EdgeS000G029082P04LogH1)) = q11EdgeS000G029082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 0 5 q11EdgeS000G029082P04LogH1 q11EdgeS000G029082P04LogH0 q11EdgeS000G029082P04LogH1_exact hBridge32
theorem q11EdgeS000G029082P04LogP0_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P04LogP0 := by
  have hBridge1 : q11EdgeS000G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P04LogP1_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P04LogP1 := by
  have hBridge1 : q11EdgeS000G029082P04LogP1 = N3.frac (29893296950358054127209) (858615073889504329844329) := rfl
  have hBridge2 : q11EdgeS000G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt4 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge8 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge10 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29893296950358054127209 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 1 * 858615073889504329844329 := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogP0 * (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29893296950358054127209 : Int) * 858615073889504329844329 = (29893296950358054127209 : Int) * 858615073889504329844329 := rfl
  have hBridge19 : (q11EdgeS000G029082P04LogP0 * (q11EdgeS000G029082P04LogY ^ 2)) = q11EdgeS000G029082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 0 q11EdgeS000G029082P04LogP0 q11EdgeS000G029082P04LogP1 q11EdgeS000G029082P04LogP0_exact hBridge19
theorem q11EdgeS000G029082P04LogP2_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P04LogP2 := by
  have hBridge1 : q11EdgeS000G029082P04LogP2 = N3.frac (893609202562286139197791626183111398754129681) (737219845110278979997427198753842842913373460241) := rfl
  have hBridge2 : q11EdgeS000G029082P04LogP1 = N3.frac (29893296950358054127209) (858615073889504329844329) := rfl
  have hBridge3 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt4 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge8 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge10 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge9.trans hBridge8
  have hInt11 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737219845110278979997427198753842842913373460241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29893296950358054127209 : Int) * (29893296950358054127209 : Int) * (737219845110278979997427198753842842913373460241 : Int) = (893609202562286139197791626183111398754129681 : Int) * 858615073889504329844329 * 858615073889504329844329 := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogP1 * (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (893609202562286139197791626183111398754129681) (737219845110278979997427198753842842913373460241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737219845110278979997427198753842842913373460241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737219845110278979997427198753842842913373460241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (893609202562286139197791626183111398754129681 : Int) * 737219845110278979997427198753842842913373460241 = (893609202562286139197791626183111398754129681 : Int) * 737219845110278979997427198753842842913373460241 := rfl
  have hBridge19 : (q11EdgeS000G029082P04LogP1 * (q11EdgeS000G029082P04LogY ^ 2)) = q11EdgeS000G029082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 1 q11EdgeS000G029082P04LogP1 q11EdgeS000G029082P04LogP2 q11EdgeS000G029082P04LogP1_exact hBridge19
theorem q11EdgeS000G029082P04LogP3_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P04LogP3 := by
  have hBridge1 : q11EdgeS000G029082P04LogP3 = N3.frac (26712925249767080892997989715745327682020301336838702022914856590329) (632988071782171123733615223777748924654728009694834851185284583600823289) := rfl
  have hBridge2 : q11EdgeS000G029082P04LogP2 = N3.frac (893609202562286139197791626183111398754129681) (737219845110278979997427198753842842913373460241) := rfl
  have hBridge3 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt4 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge8 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge10 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge9.trans hBridge8
  have hInt11 : (737219845110278979997427198753842842913373460241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632988071782171123733615223777748924654728009694834851185284583600823289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (893609202562286139197791626183111398754129681 : Int) * (29893296950358054127209 : Int) * (632988071782171123733615223777748924654728009694834851185284583600823289 : Int) = (26712925249767080892997989715745327682020301336838702022914856590329 : Int) * 737219845110278979997427198753842842913373460241 * 858615073889504329844329 := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogP2 * (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (26712925249767080892997989715745327682020301336838702022914856590329) (632988071782171123733615223777748924654728009694834851185284583600823289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632988071782171123733615223777748924654728009694834851185284583600823289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632988071782171123733615223777748924654728009694834851185284583600823289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26712925249767080892997989715745327682020301336838702022914856590329 : Int) * 632988071782171123733615223777748924654728009694834851185284583600823289 = (26712925249767080892997989715745327682020301336838702022914856590329 : Int) * 632988071782171123733615223777748924654728009694834851185284583600823289 := rfl
  have hBridge19 : (q11EdgeS000G029082P04LogP2 * (q11EdgeS000G029082P04LogY ^ 2)) = q11EdgeS000G029082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 2 q11EdgeS000G029082P04LogP2 q11EdgeS000G029082P04LogP3 q11EdgeS000G029082P04LogP2_exact hBridge19
theorem q11EdgeS000G029082P04LogP4_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P04LogP4 := by
  have hBridge1 : q11EdgeS000G029082P04LogP4 = N3.frac (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761) (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081) := rfl
  have hBridge2 : q11EdgeS000G029082P04LogP3 = N3.frac (26712925249767080892997989715745327682020301336838702022914856590329) (632988071782171123733615223777748924654728009694834851185284583600823289) := rfl
  have hBridge3 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt4 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge8 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge10 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge9.trans hBridge8
  have hInt11 : (632988071782171123733615223777748924654728009694834851185284583600823289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26712925249767080892997989715745327682020301336838702022914856590329 : Int) * (29893296950358054127209 : Int) * (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 : Int) = (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761 : Int) * 632988071782171123733615223777748924654728009694834851185284583600823289 * 858615073889504329844329 := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogP3 * (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761) (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761 : Int) * 543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 = (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761 : Int) * 543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 := rfl
  have hBridge19 : (q11EdgeS000G029082P04LogP3 * (q11EdgeS000G029082P04LogY ^ 2)) = q11EdgeS000G029082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 3 q11EdgeS000G029082P04LogP3 q11EdgeS000G029082P04LogP4 q11EdgeS000G029082P04LogP3_exact hBridge19
theorem q11EdgeS000G029082P04LogP5_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P04LogP5 := by
  have hBridge1 : q11EdgeS000G029082P04LogP5 = N3.frac (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049) (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649) := rfl
  have hBridge2 : q11EdgeS000G029082P04LogP4 = N3.frac (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761) (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081) := rfl
  have hBridge3 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt4 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge8 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge10 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge9.trans hBridge8
  have hInt11 : (543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798537406904004940604564692805503266500750795098706779900540469993396496891119651765161761 : Int) * (29893296950358054127209 : Int) * (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 : Int) = (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049 : Int) * 543493100024423730093084213157457375819581800471793700219308674041207124421149967716617607778081 * 858615073889504329844329 := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogP4 * (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049) (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049 : Int) * 466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 = (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049 : Int) * 466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 := rfl
  have hBridge19 : (q11EdgeS000G029082P04LogP4 * (q11EdgeS000G029082P04LogY ^ 2)) = q11EdgeS000G029082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 4 q11EdgeS000G029082P04LogP4 q11EdgeS000G029082P04LogP5 q11EdgeS000G029082P04LogP4_exact hBridge19
theorem q11EdgeS000G029082P04LogP6_exact : (q11EdgeS000G029082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P04LogP6 := by
  have hBridge1 : q11EdgeS000G029082P04LogP6 = N3.frac (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241) (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521) := rfl
  have hBridge2 : q11EdgeS000G029082P04LogP5 = N3.frac (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049) (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649) := rfl
  have hBridge3 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hInt4 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge8 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge10 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge9.trans hBridge8
  have hInt11 : (466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23870915830550319448032116467375229035585782589513171186027427986087064902466859804884400115173491960567556455049 : Int) * (29893296950358054127209 : Int) * (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 : Int) = (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241 : Int) * 466651368235906348509047697773985469404599457477081345512388253921976678202358097277744156212989124063344148970308352649 * 858615073889504329844329 := rfl
  have hBridge15 : (q11EdgeS000G029082P04LogP5 * (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241) (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241 : Int) * 400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 = (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241 : Int) * 400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 := rfl
  have hBridge19 : (q11EdgeS000G029082P04LogP5 * (q11EdgeS000G029082P04LogY ^ 2)) = q11EdgeS000G029082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04LogY ^ 2) 5 q11EdgeS000G029082P04LogP5 q11EdgeS000G029082P04LogP6 q11EdgeS000G029082P04LogP5_exact hBridge19
def q11EdgeS000G029082P04LogPositive : QI := ⟨((554533936559 : Rat) / 549755813888), ((1109067874635 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P04LogPositive_exact : logPos q11EdgeS000G029082P04LogArgument q11EdgeS000G029082P04LogK = q11EdgeS000G029082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P04LogArgument q11EdgeS000G029082P04LogK q11EdgeS000G029082P04LogDown q11EdgeS000G029082P04LogUp q11EdgeS000G029082P04LogY q11EdgeS000G029082P04LogH0 q11EdgeS000G029082P04LogP6 q11EdgeS000G029082P04LogPositive
    q11EdgeS000G029082P04LogDown_exact q11EdgeS000G029082P04LogUp_exact q11EdgeS000G029082P04LogY_exact q11EdgeS000G029082P04LogH0_exact q11EdgeS000G029082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04LogDown = N3.frac (376859032685) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G029082P04LogUp = N3.frac (753718065371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P04LogY = N3.frac (-172896781203) (926614846573) := rfl
  have hBridge7 : q11EdgeS000G029082P04LogH0 = N3.frac (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108) (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865) := rfl
  have hBridge8 : q11EdgeS000G029082P04LogP6 = N3.frac (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241) (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376859032685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376859032684 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926614846573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926614846572 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172896781203 : Int) * 1 < (0 : Int) * 926614846573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172896781202 rfl
  have hBridge16 : q11EdgeS000G029082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082P04LogY) = N3.frac (172896781203) (926614846573) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172896781203) (926614846573))
  have hInt18 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172896781203 : Int) * (181790450733897460436818277583185914755840563536287993736004882179425042727173814461165222255944342842958125154427169888108 : Int) * (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) = (-31430983785333419992581918544771414735211975080085805203769870657515845400739097421443000772818875110664549954116084978942718867633924 : Int) * 926614846573 * 179660776770823944175983363642984405720770791128676318022269477759961021107907867451931500142000812764387497353568715769865 := rfl
  have hBridge22 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0) = N3.frac (-31430983785333419992581918544771414735211975080085805203769870657515845400739097421443000772818875110664549954116084978942718867633924) (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31430983785333419992581918544771414735211975080085805203769870657515845400739097421443000772818875110664549954116084978942718867633924 : Int) * (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) = (-62861967570666839985163837089542829470423950160171610407539741315031690801478194842886001545637750221329099908232169957885437735267848 : Int) * 1 * 166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) = N3.frac (-62861967570666839985163837089542829470423950160171610407539741315031690801478194842886001545637750221329099908232169957885437735267848) (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371270383464843287067796959976702956210824639348695961948497409182062988167091856527456269756014558134491390897106257496714239262050748290965515486214285533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172896781203 : Int) * (713580375399643661110771346664353986729354990101900324387238962058063957786858132300165741263980243864061639388222878471344403736328241 : Int) * (371270383464843287067796959976702956210824639348695961948497409182062988167091856527456269756014558134491390897106257496714239262050748290965515486214285533 : Int) = (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * 926614846573 * 400673899018511023219878503513327665481508901949744242637888793496141232226493952009997512228814412528180810647683765899420352479095598604777521 := rfl
  have hBridge32 : ((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) = N3.frac (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923) (371270383464843287067796959976702956210824639348695961948497409182062988167091856527456269756014558134491390897106257496714239262050748290965515486214285533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926614846573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172896781203 : Int) * (-172896781203 : Int) * (858615073889504329844329 : Int) = (29893296950358054127209 : Int) * 926614846573 * 926614846573 := rfl
  have hBridge37 : (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) = N3.frac (29893296950358054127209) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082P04LogY ^ 2) = (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogY) := pow_two q11EdgeS000G029082P04LogY
  have hBridge39 : (q11EdgeS000G029082P04LogY ^ 2) = N3.frac (29893296950358054127209) (858615073889504329844329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858615073889504329844329 - (29893296950358054127209 : Int) * 1) * (858615073889504329844329 : Int) = (828721776939146275717120 : Int) * 1 * 858615073889504329844329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2)) = N3.frac (828721776939146275717120) (858615073889504329844329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (371270383464843287067796959976702956210824639348695961948497409182062988167091856527456269756014558134491390897106257496714239262050748290965515486214285533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858615073889504329844329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (358344339933471350076737188721190380074142722004262851959254835969071464309259113494878095069675711934572099087909627927141180434799381416468556888135434240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828721776939146275717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * 858615073889504329844329 * (358344339933471350076737188721190380074142722004262851959254835969071464309259113494878095069675711934572099087909627927141180434799381416468556888135434240 : Int) = (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * 371270383464843287067796959976702956210824639348695961948497409182062988167091856527456269756014558134491390897106257496714239262050748290965515486214285533 * (828721776939146275717120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))) = N3.frac (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923) (358344339933471350076737188721190380074142722004262851959254835969071464309259113494878095069675711934572099087909627927141180434799381416468556888135434240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (358344339933471350076737188721190380074142722004262851959254835969071464309259113494878095069675711934572099087909627927141180434799381416468556888135434240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * (179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 : Int) = (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * 1 * 358344339933471350076737188721190380074142722004262851959254835969071464309259113494878095069675711934572099087909627927141180434799381416468556888135434240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2)))) = N3.frac (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923) (179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G029082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G029082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753718065371 : Int) * 549755813888 - (376859032685 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G029082P04LogUp - q11EdgeS000G029082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753718065370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376859032685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753718065370 : Int) = (1 : Int) * 1099511627776 * (376859032685 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082P04LogUp - q11EdgeS000G029082P04LogDown) / q11EdgeS000G029082P04LogDown) = N3.frac (1) (753718065370) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62861967570666839985163837089542829470423950160171610407539741315031690801478194842886001545637750221329099908232169957885437735267848 : Int) * 179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 - (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * 166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645) * (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 : Int) = (-5209508156205333939294955614079576519681368189805699335700032074330137202175141134273213718342560023474970948855601545043378804324040548438308716699195667847 : Int) * 166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 * 179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) = N3.frac (-5209508156205333939294955614079576519681368189805699335700032074330137202175141134273213718342560023474970948855601545043378804324040548438308716699195667847) (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5209508156205333939294955614079576519681368189805699335700032074330137202175141134273213718342560023474970948855601545043378804324040548438308716699195667847 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240) * (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 : Int) = (1327148938052290735198867128108733247008425639307126916339567148222139293568830920674906453714416301314147857160410977544298848461810620772899588233823330095926545123321641 : Int) * 13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogK : Rat) * L2.lo)) = N3.frac (1327148938052290735198867128108733247008425639307126916339567148222139293568830920674906453714416301314147857160410977544298848461810620772899588233823330095926545123321641) (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2759251417487729395590876353153165926570898959432823960086262236961850275181295173910561332036502981896205162976904135038987089347955236906807888038642843648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62861967570666839985163837089542829470423950160171610407539741315031690801478194842886001545637750221329099908232169957885437735267848 : Int) * 179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 + (123375750036226793759234913470788475122886055300964491060095179868229902691254638609102983287954700888279248540211057794058892478058439586766853923 : Int) * 166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645) * (2759251417487729395590876353153165926570898959432823960086262236961850275181295173910561332036502981896205162976904135038987089347955236906807888038642843648 : Int) = (-1041901627441093686743205875031479969035988604176249363870300090215095900493547223963999874508140119425989402412119453970175180807794221363461804067420032741 : Int) * 166476343102683031415423541413444461454783610100998235924783786931807117296364463075991127456585810832914220858596519097106102551922645 * 179172169966735675038368594360595190037071361002131425979627417984535732154629556747439047534837855967286049543954813963570590217399690708234278444067717120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) = N3.frac (-1041901627441093686743205875031479969035988604176249363870300090215095900493547223963999874508140119425989402412119453970175180807794221363461804067420032741) (2759251417487729395590876353153165926570898959432823960086262236961850275181295173910561332036502981896205162976904135038987089347955236906807888038642843648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2759251417487729395590876353153165926570898959432823960086262236961850275181295173910561332036502981896205162976904135038987089347955236906807888038642843648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753718065370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1041901627441093686743205875031479969035988604176249363870300090215095900493547223963999874508140119425989402412119453970175180807794221363461804067420032741 : Int) * 753718065370 + (1 : Int) * 2759251417487729395590876353153165926570898959432823960086262236961850275181295173910561332036502981896205162976904135038987089347955236906807888038642843648) * (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 : Int) = (-5209508137187164166216926686138945196850746334118734737735101022461063152240711639795220587040336271876514596896565036917474480935444446754524254840861624953 : Int) * 2759251417487729395590876353153165926570898959432823960086262236961850275181295173910561332036502981896205162976904135038987089347955236906807888038642843648 * 753718065370 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogUp - q11EdgeS000G029082P04LogDown) / q11EdgeS000G029082P04LogDown)) = N3.frac (-5209508137187164166216926686138945196850746334118734737735101022461063152240711639795220587040336271876514596896565036917474480935444446754524254840861624953) (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5209508137187164166216926686138945196850746334118734737735101022461063152240711639795220587040336271876514596896565036917474480935444446754524254840861624953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240) * (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 : Int) = (1327148939866004740965318147597593245404968247493705310011617628250616227003822005426761506095363099957027530668044333442666384531524703780156509310770885186169701449652439 : Int) * 13796257087438646977954381765765829632854494797164119800431311184809251375906475869552806660182514909481025814884520675194935446739776184534039440193214218240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogUp - q11EdgeS000G029082P04LogDown) / q11EdgeS000G029082P04LogDown)) + ((q11EdgeS000G029082P04LogK : Rat) * L2.hi)) = N3.frac (1327148939866004740965318147597593245404968247493705310011617628250616227003822005426761506095363099957027530668044333442666384531524703780156509310770885186169701449652439) (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109067873118 : Int) * 1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 ≤ (1327148938052290735198867128108733247008425639307126916339567148222139293568830920674906453714416301314147857160410977544298848461810620772899588233823330095926545123321641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1101330770337246918563549479751227277887069258501190364161460958272980638949438193307314183862175602217515393470924413606048273797456386008882213464333855471292155917500416 rfl
  have hInt115 : (1327148938052290735198867128108733247008425639307126916339567148222139293568830920674906453714416301314147857160410977544298848461810620772899588233823330095926545123321641 : Int) * 1099511627776 < ((1109067873118 : Int)+1) * 1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214382834345546410480256764695129460475671715654628556015170128535152617572404369325514210091387602498311195625576047514074201515708914792780178216690144528707844082499583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogK : Rat) * L2.lo))) = N3.frac (1109067873118) 1099511627776 := root129_rdn_cert (1109067873118 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109067874635 : Int)-1) * 1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 < (1327148939866004740965318147597593245404968247493705310011617628250616227003822005426761506095363099957027530668044333442666384531524703780156509310770885186169701449652439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679144871622571016924439234629724977737145580467268588141585272318810423396234920924027974149094783505781028383845760626100521259098884645265671688637243479300114338545663 rfl
  have hInt119 : (1327148939866004740965318147597593245404968247493705310011617628250616227003822005426761506095363099957027530668044333442666384531524703780156509310770885186169701449652439 : Int) * 1099511627776 ≤ (1109067874635 : Int) * 1315713604682793329043806244446356738362740974155818920176631086808133256521842562632828393953563204715826589096500461120122475313165300801662391681024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 636568733060222312119367009816631760625595393688550332035045814489322833125607641708800419804468421210045560712654700494021954054066416156396719992386756520699885661454336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogUp - q11EdgeS000G029082P04LogDown) / q11EdgeS000G029082P04LogDown)) + ((q11EdgeS000G029082P04LogK : Rat) * L2.hi))) = N3.frac (1109067874635) 1099511627776 := root129_rup_cert (1109067874635 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082P04LogPositive.lo = N3.frac (554533936559) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G029082P04LogPositive.hi = N3.frac (1109067874635) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109067873118 : Int) * 549755813888 = (554533936559 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogK : Rat) * L2.lo))) = q11EdgeS000G029082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109067874635 : Int) * 1099511627776 = (1109067874635 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082P04LogY * q11EdgeS000G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P04LogY) * q11EdgeS000G029082P04LogP6) / ((1 : Rat) - (q11EdgeS000G029082P04LogY ^ 2))))) + ((q11EdgeS000G029082P04LogUp - q11EdgeS000G029082P04LogDown) / q11EdgeS000G029082P04LogDown)) + ((q11EdgeS000G029082P04LogK : Rat) * L2.hi))) = q11EdgeS000G029082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082P04LogValue : QI := ⟨((554533936559 : Rat) / 549755813888), ((1109067874635 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P04LogValue_exact : logI q11EdgeS000G029082P04LogArgument = q11EdgeS000G029082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P04LogArgument q11EdgeS000G029082P04LogK q11EdgeS000G029082P04LogPositive q11EdgeS000G029082P04LogValue q11EdgeS000G029082P04LogK_exact q11EdgeS000G029082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04LogArgument = N3.frac (68620488669150621944340949806048939540209081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (68620488669150621944340949806048939540209081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68620488669150621944340949806048939540209080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P04LogPositive.lo = N3.frac (554533936559) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G029082P04LogPositive.hi = N3.frac (1109067874635) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082P04LogValue.lo = N3.frac (554533936559) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G029082P04LogValue.hi = N3.frac (1109067874635) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554533936559 : Int) * 549755813888 = (554533936559 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G029082P04LogPositive.lo = q11EdgeS000G029082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109067874635 : Int) * 1099511627776 = (1109067874635 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082P04LogPositive.hi = q11EdgeS000G029082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P04AtanMagnitude : Rat := ((8279694945739566369259 : Rat) / 259114404550000000000)
def q11EdgeS000G029082P04AtanReduced : Rat := ((259114404550000000000 : Rat) / 8279694945739566369259)
def q11EdgeS000G029082P04AtanRatio : Rat := ((259114404550000000000 : Rat) / 8279694945739566369259)
def q11EdgeS000G029082P04AtanDown : Rat := ((8602348957 : Rat) / 274877906944)
def q11EdgeS000G029082P04AtanUp : Rat := ((34409395829 : Rat) / 1099511627776)
def q11EdgeS000G029082P04AtanIndex : Nat := 0
theorem q11EdgeS000G029082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P04AtanArgument = q11EdgeS000G029082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P04AtanArgument = N3.frac (8279694945739566369259) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (8279694945739566369259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279694945739566369259 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P04AtanMagnitude = N3.frac (8279694945739566369259) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8279694945739566369259 : Int) * 259114404550000000000 = (8279694945739566369259 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P04AtanArgument = q11EdgeS000G029082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P04AtanMagnitude = q11EdgeS000G029082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P04AtanMagnitude = N3.frac (8279694945739566369259) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (8279694945739566369259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8020580541189566369258 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (8279694945739566369259 : Int) = (259114404550000000000 : Int) * 1 * (8279694945739566369259 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P04AtanMagnitude) = N3.frac (259114404550000000000) (8279694945739566369259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P04AtanReduced = N3.frac (259114404550000000000) (8279694945739566369259) := rfl
  have hInt14 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 8279694945739566369259 = (259114404550000000000 : Int) * 8279694945739566369259 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P04AtanMagnitude) = q11EdgeS000G029082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P04AtanIndex_exact : atIdx q11EdgeS000G029082P04AtanReduced = q11EdgeS000G029082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P04AtanReduced = N3.frac (259114404550000000000) (8279694945739566369259) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8279694945739566369259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8279694945739566369258 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 8279694945739566369259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6206779709339566369258 rfl
  have hBridge13 : q11EdgeS000G029082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P04AtanIndex]
theorem q11EdgeS000G029082P04AtanRatio_exact : (q11EdgeS000G029082P04AtanReduced - (q11EdgeS000G029082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P04AtanReduced * ((q11EdgeS000G029082P04AtanIndex : Rat) / 4)) = q11EdgeS000G029082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P04AtanReduced = N3.frac (259114404550000000000) (8279694945739566369259) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 8279694945739566369259) * (8279694945739566369259 : Int) = (259114404550000000000 : Int) * 8279694945739566369259 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P04AtanReduced - ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (8279694945739566369259) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8279694945739566369259 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P04AtanReduced * ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P04AtanReduced * ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (8279694945739566369259 : Int) = (259114404550000000000 : Int) * 8279694945739566369259 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P04AtanReduced - ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P04AtanReduced * ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (8279694945739566369259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P04AtanRatio = N3.frac (259114404550000000000) (8279694945739566369259) := rfl
  have hInt35 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8279694945739566369259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 8279694945739566369259 = (259114404550000000000 : Int) * 8279694945739566369259 := rfl
  have hBridge38 : ((q11EdgeS000G029082P04AtanReduced - ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P04AtanReduced * ((q11EdgeS000G029082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P04AtanDown_exact : rdn q11EdgeS000G029082P04AtanRatio = q11EdgeS000G029082P04AtanDown := by
  have hBridge1 : q11EdgeS000G029082P04AtanRatio = N3.frac (259114404550000000000) (8279694945739566369259) := rfl
  have hInt2 : 0 < (8279694945739566369259 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34409395828 : Int) * 8279694945739566369259 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3935759379890257948548 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((34409395828 : Int)+1) * 8279694945739566369259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4343935565849308420710 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P04AtanRatio) = N3.frac (34409395828) 1099511627776 := root129_rdn_cert (34409395828 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34409395828 : Int) * 274877906944 = (8602348957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P04AtanRatio) = q11EdgeS000G029082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P04AtanUp_exact : rup q11EdgeS000G029082P04AtanRatio = q11EdgeS000G029082P04AtanUp := by
  have hBridge1 : q11EdgeS000G029082P04AtanRatio = N3.frac (259114404550000000000) (8279694945739566369259) := rfl
  have hInt2 : 0 < (8279694945739566369259 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34409395829 : Int)-1) * 8279694945739566369259 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3935759379890257948547 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (34409395829 : Int) * 8279694945739566369259 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4343935565849308420711 rfl
  have hBridge5 : (rup q11EdgeS000G029082P04AtanRatio) = N3.frac (34409395829) 1099511627776 := root129_rup_cert (34409395829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P04AtanUp = N3.frac (34409395829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34409395829 : Int) * 1099511627776 = (34409395829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P04AtanRatio) = q11EdgeS000G029082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P04AtanH0 : Rat := ((8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G029082P04AtanH1 : Rat := ((37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G029082P04AtanH2 : Rat := ((298722926331364649433579835597804362664921336264852194098271129572875453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G029082P04AtanH3 : Rat := ((564759900224579457111585662112453396655043369839 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G029082P04AtanH4 : Rat := ((830470497316855566719855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G029082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P04AtanP1 : Rat := ((74000407577998987849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G029082P04AtanP2 : Rat := ((5476060321709970026910939040468449646801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G029082P04AtanP3 : Rat := ((405230695728246041297642438233504801979183394676199540721049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G029082P04AtanP4 : Rat := ((29987236647006300428436648399830100231788251797529573316961929093667981649533601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G029082P04AtanP5 : Rat := ((2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G029082P04AtanP6 : Rat := ((164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G029082P04AtanH6_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 6 0 = q11EdgeS000G029082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P04AtanH5_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 5 1 = q11EdgeS000G029082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-74000407577998987849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH6)) = q11EdgeS000G029082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P04AtanDown ^ 2) 5 0 q11EdgeS000G029082P04AtanH6 q11EdgeS000G029082P04AtanH5 q11EdgeS000G029082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6dfedafe78575e34 : q11EdgeS000G029082P04AtanH4 = N3.frac (830470497316855566719855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanH4_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 4 2 = q11EdgeS000G029082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH4 = N3.frac (830470497316855566719855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6dfedafe78575e34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-74000407577998987849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-74000407577998987849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH5) = N3.frac (-74000407577998987849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-74000407577998987849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830470497316855566719855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH5)) = N3.frac (830470497316855566719855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830470497316855566719855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830470497316855566719855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH5)) = q11EdgeS000G029082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P04AtanDown ^ 2) 4 1 q11EdgeS000G029082P04AtanH5 q11EdgeS000G029082P04AtanH4 q11EdgeS000G029082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb552f06f8b4fd00 : q11EdgeS000G029082P04AtanH3 = N3.frac (564759900224579457111585662112453396655043369839) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanH3_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 3 3 = q11EdgeS000G029082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH3 = N3.frac (564759900224579457111585662112453396655043369839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb552f06f8b4fd00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P04AtanH4 = N3.frac (830470497316855566719855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6dfedafe78575e34
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-74000407577998987849 : Int) * (830470497316855566719855 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-61455155282950826785083112792382478932041895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH4) = N3.frac (-61455155282950826785083112792382478932041895) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-61455155282950826785083112792382478932041895 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564759900224579457111585662112453396655043369839 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH4)) = N3.frac (564759900224579457111585662112453396655043369839) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564759900224579457111585662112453396655043369839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564759900224579457111585662112453396655043369839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH4)) = q11EdgeS000G029082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P04AtanDown ^ 2) 3 2 q11EdgeS000G029082P04AtanH4 q11EdgeS000G029082P04AtanH3 q11EdgeS000G029082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5f952fb84464427 : q11EdgeS000G029082P04AtanH2 = N3.frac (298722926331364649433579835597804362664921336264852194098271129572875453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanH2_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 2 4 = q11EdgeS000G029082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH2 = N3.frac (298722926331364649433579835597804362664921336264852194098271129572875453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5f952fb84464427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P04AtanH3 = N3.frac (564759900224579457111585662112453396655043369839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb552f06f8b4fd00
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-74000407577998987849 : Int) * (564759900224579457111585662112453396655043369839 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-41792462800328921937605537413860448873464218455534714441140174086311 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH3) = N3.frac (-41792462800328921937605537413860448873464218455534714441140174086311) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-41792462800328921937605537413860448873464218455534714441140174086311 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298722926331364649433579835597804362664921336264852194098271129572875453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH3)) = N3.frac (298722926331364649433579835597804362664921336264852194098271129572875453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298722926331364649433579835597804362664921336264852194098271129572875453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298722926331364649433579835597804362664921336264852194098271129572875453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH3)) = q11EdgeS000G029082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P04AtanDown ^ 2) 2 3 q11EdgeS000G029082P04AtanH3 q11EdgeS000G029082P04AtanH2 q11EdgeS000G029082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f5e6bfb794e55dd : q11EdgeS000G029082P04AtanH1 = N3.frac (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanH1_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 1 5 = q11EdgeS000G029082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH1 = N3.frac (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4f5e6bfb794e55dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P04AtanH2 = N3.frac (298722926331364649433579835597804362664921336264852194098271129572875453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5f952fb84464427
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-74000407577998987849 : Int) * (298722926331364649433579835597804362664921336264852194098271129572875453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-22105618301413549990317385456778467271846524973623978856404207967130123816209314518537370597 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH2) = N3.frac (-22105618301413549990317385456778467271846524973623978856404207967130123816209314518537370597) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-22105618301413549990317385456778467271846524973623978856404207967130123816209314518537370597 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH2)) = N3.frac (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH2)) = q11EdgeS000G029082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P04AtanDown ^ 2) 1 4 q11EdgeS000G029082P04AtanH2 q11EdgeS000G029082P04AtanH1 q11EdgeS000G029082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_232ff18324a6154d : q11EdgeS000G029082P04AtanH0 = N3.frac (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanH0_exact : hsum (-q11EdgeS000G029082P04AtanDown ^ 2) 0 6 = q11EdgeS000G029082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge8 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (-74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P04AtanH0 = N3.frac (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_232ff18324a6154d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P04AtanH1 = N3.frac (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4f5e6bfb794e55dd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-74000407577998987849 : Int) * (37622319224359889324250558936348529948959289389972877932899471296101836295810253015750646137883 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2784066956632218556681487105597761945756648967686307584306487660773875146351420676147142827176793441045134895583667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH1) = N3.frac (-2784066956632218556681487105597761945756648967686307584306487660773875146351420676147142827176793441045134895583667) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2784066956632218556681487105597761945756648967686307584306487660773875146351420676147142827176793441045134895583667 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH1)) = N3.frac (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P04AtanDown ^ 2)) * q11EdgeS000G029082P04AtanH1)) = q11EdgeS000G029082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P04AtanDown ^ 2) 0 5 q11EdgeS000G029082P04AtanH1 q11EdgeS000G029082P04AtanH0 q11EdgeS000G029082P04AtanH1_exact hBridge33
theorem q11EdgeS000G029082P04AtanP0_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b33806d06bf8b96e : q11EdgeS000G029082P04AtanP1 = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanP1_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP1 = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b33806d06bf8b96e
  have hBridge2 : q11EdgeS000G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge10 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (74000407577998987849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04AtanP0 * (q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74000407577998987849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (74000407577998987849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P04AtanP0 * (q11EdgeS000G029082P04AtanDown ^ 2)) = q11EdgeS000G029082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04AtanDown ^ 2) 0 q11EdgeS000G029082P04AtanP0 q11EdgeS000G029082P04AtanP1 q11EdgeS000G029082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a39923c37f5f0e15 : q11EdgeS000G029082P04AtanP2 = N3.frac (5476060321709970026910939040468449646801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanP2_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP2 = N3.frac (5476060321709970026910939040468449646801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a39923c37f5f0e15
  have hBridge2 : q11EdgeS000G029082P04AtanP1 = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b33806d06bf8b96e
  have hBridge3 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge10 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74000407577998987849 : Int) * (74000407577998987849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (5476060321709970026910939040468449646801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04AtanP1 * (q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (5476060321709970026910939040468449646801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5476060321709970026910939040468449646801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (5476060321709970026910939040468449646801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P04AtanP1 * (q11EdgeS000G029082P04AtanDown ^ 2)) = q11EdgeS000G029082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04AtanDown ^ 2) 1 q11EdgeS000G029082P04AtanP1 q11EdgeS000G029082P04AtanP2 q11EdgeS000G029082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21e22cf75c5234ea : q11EdgeS000G029082P04AtanP3 = N3.frac (405230695728246041297642438233504801979183394676199540721049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanP3_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP3 = N3.frac (405230695728246041297642438233504801979183394676199540721049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21e22cf75c5234ea
  have hBridge2 : q11EdgeS000G029082P04AtanP2 = N3.frac (5476060321709970026910939040468449646801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a39923c37f5f0e15
  have hBridge3 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge10 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5476060321709970026910939040468449646801 : Int) * (74000407577998987849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (405230695728246041297642438233504801979183394676199540721049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04AtanP2 * (q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (405230695728246041297642438233504801979183394676199540721049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405230695728246041297642438233504801979183394676199540721049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (405230695728246041297642438233504801979183394676199540721049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P04AtanP2 * (q11EdgeS000G029082P04AtanDown ^ 2)) = q11EdgeS000G029082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04AtanDown ^ 2) 2 q11EdgeS000G029082P04AtanP2 q11EdgeS000G029082P04AtanP3 q11EdgeS000G029082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_973e2b8224b9646c : q11EdgeS000G029082P04AtanP4 = N3.frac (29987236647006300428436648399830100231788251797529573316961929093667981649533601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanP4_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP4 = N3.frac (29987236647006300428436648399830100231788251797529573316961929093667981649533601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_973e2b8224b9646c
  have hBridge2 : q11EdgeS000G029082P04AtanP3 = N3.frac (405230695728246041297642438233504801979183394676199540721049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_21e22cf75c5234ea
  have hBridge3 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge10 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405230695728246041297642438233504801979183394676199540721049 : Int) * (74000407577998987849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (29987236647006300428436648399830100231788251797529573316961929093667981649533601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04AtanP3 * (q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (29987236647006300428436648399830100231788251797529573316961929093667981649533601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29987236647006300428436648399830100231788251797529573316961929093667981649533601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (29987236647006300428436648399830100231788251797529573316961929093667981649533601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P04AtanP3 * (q11EdgeS000G029082P04AtanDown ^ 2)) = q11EdgeS000G029082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04AtanDown ^ 2) 3 q11EdgeS000G029082P04AtanP3 q11EdgeS000G029082P04AtanP4 q11EdgeS000G029082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c3ca225f8aa9a22 : q11EdgeS000G029082P04AtanP5 = N3.frac (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanP5_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP5 = N3.frac (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3c3ca225f8aa9a22
  have hBridge2 : q11EdgeS000G029082P04AtanP4 = N3.frac (29987236647006300428436648399830100231788251797529573316961929093667981649533601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_973e2b8224b9646c
  have hBridge3 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge10 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29987236647006300428436648399830100231788251797529573316961929093667981649533601 : Int) * (74000407577998987849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04AtanP4 * (q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P04AtanP4 * (q11EdgeS000G029082P04AtanDown ^ 2)) = q11EdgeS000G029082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04AtanDown ^ 2) 4 q11EdgeS000G029082P04AtanP4 q11EdgeS000G029082P04AtanP5 q11EdgeS000G029082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25f06ad3817bc2bf : q11EdgeS000G029082P04AtanP6 = N3.frac (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanP6_exact : (q11EdgeS000G029082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P04AtanP6 = N3.frac (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_25f06ad3817bc2bf
  have hBridge2 : q11EdgeS000G029082P04AtanP5 = N3.frac (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3c3ca225f8aa9a22
  have hBridge3 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8602348957 : Int) * (8602348957 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (74000407577998987849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P04AtanDown ^ 2) = (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanDown) := pow_two q11EdgeS000G029082P04AtanDown
  have hBridge10 : (q11EdgeS000G029082P04AtanDown ^ 2) = N3.frac (74000407577998987849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2219067734016373993626668498865723980522808368373499854252771012285404444740617142464733820916214249 : Int) * (74000407577998987849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P04AtanP5 * (q11EdgeS000G029082P04AtanDown ^ 2)) = N3.frac (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P04AtanP5 * (q11EdgeS000G029082P04AtanDown ^ 2)) = q11EdgeS000G029082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P04AtanDown ^ 2) 5 q11EdgeS000G029082P04AtanP5 q11EdgeS000G029082P04AtanP6 q11EdgeS000G029082P04AtanP5_exact hBridge19
def q11EdgeS000G029082P04AtanSeries : QI := ⟨((72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Rat) / (45045 * 2 ^ 494)), ((72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G029082P04AtanShifted : QI := ⟨((72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Rat) / (45045 * 2 ^ 494)), ((72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G029082P04AtanPositive : QI := ⟨((67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G029082P04AtanValue : QI := ⟨((1692710657127 : Rat) / 1099511627776), ((1692710657129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c38a5b0e07cbf91d : q11EdgeS000G029082P04AtanSeries.lo = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f212ab05c81a7dd : q11EdgeS000G029082P04AtanSeries.hi = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanSeries_exact : atser q11EdgeS000G029082P04AtanRatio = q11EdgeS000G029082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P04AtanRatio q11EdgeS000G029082P04AtanDown q11EdgeS000G029082P04AtanUp q11EdgeS000G029082P04AtanH0 q11EdgeS000G029082P04AtanP6 q11EdgeS000G029082P04AtanSeries
    q11EdgeS000G029082P04AtanDown_exact q11EdgeS000G029082P04AtanUp_exact q11EdgeS000G029082P04AtanH0_exact q11EdgeS000G029082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04AtanDown = N3.frac (8602348957) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G029082P04AtanUp = N3.frac (34409395829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P04AtanH0 = N3.frac (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_232ff18324a6154d
  have hBridge7 : q11EdgeS000G029082P04AtanP6 = N3.frac (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_25f06ad3817bc2bf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8602348957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8602348957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8602348957 : Int) * (8530212899950047185852498134581753602716824386792486986443245802696190245993513252358254892996337750021140239255236173 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (73379868042873233761319022483863793735562066630076515003266128670518199950495872155189711769107192648714082465108011349595221561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanH0) = N3.frac (73379868042873233761319022483863793735562066630076515003266128670518199950495872155189711769107192648714082465108011349595221561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8602348957 : Int) * (164211916760398324422426990879402982026588557343435544008015793938772592374945591349249845578699752991969604754831660401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) = N3.frac (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) / (13 : Rat)) = N3.frac (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((73379868042873233761319022483863793735562066630076515003266128670518199950495872155189711769107192648714082465108011349595221561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanH0) - ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) / (13 : Rat))) = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((73379868042873233761319022483863793735562066630076515003266128670518199950495872155189711769107192648714082465108011349595221561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1412608210870783344999812452400080755219113822531437442794082264628727331876799360674967631846338881566627358838428374561120551757 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72077538907516885420717450477276014870278152107450666572797729945394774596829552296673037411770734964762934117267738233519679963036207547513675545324853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanH0) + ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) / (13 : Rat))) = N3.frac (72077538907516885420717450477276014870278152107450666572797729945394774596829552296673037411770734964762934117267738233519679963036207547513675545324853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34409395829 : Int) * 274877906944 - (8602348957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G029082P04AtanUp - q11EdgeS000G029082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((72077538907516885420717450477276014870278152107450666572797729945394774596829552296673037411770734964762934117267738233519679963036207547513675545324853 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanH0) + ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P04AtanUp - q11EdgeS000G029082P04AtanDown)) = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P04AtanSeries.lo = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c38a5b0e07cbf91d
  have hBridge52 : q11EdgeS000G029082P04AtanSeries.hi = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f212ab05c81a7dd
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanH0) - ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) / (13 : Rat))) = q11EdgeS000G029082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanH0) + ((q11EdgeS000G029082P04AtanDown * q11EdgeS000G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P04AtanUp - q11EdgeS000G029082P04AtanDown)) = q11EdgeS000G029082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f252d41f75b88a29 : q11EdgeS000G029082P04AtanShifted.lo = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e63d435c5b2d9ae5 : q11EdgeS000G029082P04AtanShifted.hi = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanShifted_exact : atanS q11EdgeS000G029082P04AtanReduced = q11EdgeS000G029082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P04AtanReduced q11EdgeS000G029082P04AtanRatio q11EdgeS000G029082P04AtanIndex q11EdgeS000G029082P04AtanSeries q11EdgeS000G029082P04AtanShifted
    q11EdgeS000G029082P04AtanIndex_exact q11EdgeS000G029082P04AtanRatio_exact q11EdgeS000G029082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04AtanSeries.lo = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c38a5b0e07cbf91d
  have hBridge5 : q11EdgeS000G029082P04AtanSeries.hi = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f212ab05c81a7dd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P04AtanSeries.lo) = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P04AtanSeries.hi) = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P04AtanShifted.lo = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f252d41f75b88a29
  have hBridge17 : q11EdgeS000G029082P04AtanShifted.hi = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e63d435c5b2d9ae5
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P04AtanSeries.lo) = q11EdgeS000G029082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P04AtanSeries.hi) = q11EdgeS000G029082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3361513b5f824cea : q11EdgeS000G029082P04AtanPositive.lo = N3.frac (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6879f0aee83242a0 : q11EdgeS000G029082P04AtanPositive.hi = N3.frac (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P04AtanPositive_exact : atanP q11EdgeS000G029082P04AtanMagnitude = q11EdgeS000G029082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P04AtanMagnitude q11EdgeS000G029082P04AtanReduced q11EdgeS000G029082P04AtanShifted q11EdgeS000G029082P04AtanPositive
    q11EdgeS000G029082P04AtanReduced_exact q11EdgeS000G029082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04AtanMagnitude = N3.frac (8279694945739566369259) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (8279694945739566369259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8020580541189566369258 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P04AtanShifted.lo = N3.frac (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f252d41f75b88a29
  have hBridge24 : q11EdgeS000G029082P04AtanShifted.hi = N3.frac (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e63d435c5b2d9ae5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (72077538909612274242214769669902849489562322619448092178695985435019077062243433687589390016969344621044628825151549291807952602077235779856776164814133 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P04AtanShifted.hi) = N3.frac (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (72077538907516885410928075575941486289429451812318106939129271155251913118266562202795957001864515395285408428572609784262952366285898911805110121648843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P04AtanShifted.lo) = N3.frac (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P04AtanPositive.lo = N3.frac (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3361513b5f824cea
  have hBridge46 : q11EdgeS000G029082P04AtanPositive.hi = N3.frac (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6879f0aee83242a0
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P04AtanShifted.hi) = q11EdgeS000G029082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P04AtanShifted.lo) = q11EdgeS000G029082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P04AtanValue_exact : atanI q11EdgeS000G029082P04AtanArgument = q11EdgeS000G029082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P04AtanArgument q11EdgeS000G029082P04AtanMagnitude q11EdgeS000G029082P04AtanPositive q11EdgeS000G029082P04AtanValue
    q11EdgeS000G029082P04AtanMagnitude_exact q11EdgeS000G029082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04AtanArgument = N3.frac (8279694945739566369259) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (8279694945739566369259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279694945739566369259 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P04AtanPositive.lo = N3.frac (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3361513b5f824cea
  have hBridge10 : q11EdgeS000G029082P04AtanPositive.hi = N3.frac (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6879f0aee83242a0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692710657127 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32361077975511345011978942669300063064990795356057822095526991672591515579388352104402814669569417737912305968312232816291497107747111430958969466011384978296052645888 rfl
  have hInt13 : (67651500491616065427132827347451508701432448474071797036958122312690302911360095968866449152205239373183224205723056730457122083921545107412399067055596390198126196063 : Int) * 1099511627776 < ((1692710657127 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11582410602296114382578572085710304510773455686549560870238859966885006287841754882571931709335268462367195316801442598810207287400870072672855839588615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P04AtanPositive.lo) = N3.frac (1692710657127) 1099511627776 := root129_rdn_cert (1692710657127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692710657129 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32361078422391299824519750033264980696042107889651792337617557907327963685912165756224465923274908373267232104587674766896635331964942845394539998506226466087675887615 rfl
  have hInt17 : (67651500491656031797578197372393947243524957857370049582073552345517307033982673538770249474994774864969279356924887204677990572627679449531007298411777772630836103841 : Int) * 1099511627776 ≤ (1692710657129 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11582410155416159570037764721745386879722143152955590628148293732148558181317941230750280455629777827012269180526000648205069063183038658237285307093773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G029082P04AtanPositive.hi) = N3.frac (1692710657129) 1099511627776 := root129_rup_cert (1692710657129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P04AtanValue.lo = N3.frac (1692710657127) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082P04AtanValue.hi = N3.frac (1692710657129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692710657127 : Int) * 1099511627776 = (1692710657127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P04AtanPositive.lo) = q11EdgeS000G029082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692710657129 : Int) * 1099511627776 = (1692710657129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P04AtanPositive.hi) = q11EdgeS000G029082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P04 : EV := ⟨⟨((-50894477415 : Rat) / 68719476736), ((-814311637383 : Rat) / 1099511627776)⟩, ⟨((554533936559 : Rat) / 1099511627776), ((1109067874635 : Rat) / 2199023255552)⟩, ⟨((1692710657127 : Rat) / 1099511627776), ((1692710657129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082P04AtU_exact : edge q11EdgeS000G029082P04U q11EdgeS000G029082Y = q11EdgeS000G029082P04 := by
  refine q11Edge082_exact q11EdgeS000G029082P04U q11EdgeS000G029082Y q11EdgeS000G029082P04LogArgument q11EdgeS000G029082P04AtanArgument q11EdgeS000G029082P04LogValue q11EdgeS000G029082P04AtanValue q11EdgeS000G029082P04
    q11EdgeS000G029082P04LogArgument_exact q11EdgeS000G029082P04AtanArgument_exact q11EdgeS000G029082P04LogValue_exact q11EdgeS000G029082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P04U = N3.frac (8279694945739566369259) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (8279694945739566369259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279694945739566369259 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P04LogValue.lo = N3.frac (554533936559) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G029082P04LogValue.hi = N3.frac (1109067874635) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554533936559 : Int) * (1099511627776 : Int) = (554533936559 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) = N3.frac (554533936559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109067874635 : Int) * (2199023255552 : Int) = (1109067874635 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) = N3.frac (1109067874635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P04AtanValue.lo = N3.frac (1692710657127) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082P04AtanValue.hi = N3.frac (1692710657129) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554533936559 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544977691217 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) - (1 : Rat)) = N3.frac (-544977691217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8279694945739566369259 : Int) * (-544977691217 : Int) * (5500373550968426333223339950080000 : Int) = (-4512249035510212970485509103098203 : Int) * 5002560602377731205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4512249035510212970485509103098203) (5500373550968426333223339950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1692710657127 : Int) * (8594333673388166145661468672 : Int) = (685321428120159091762265625 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.lo) = N3.frac (685321428120159091762265625) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4512249035510212970485509103098203 : Int) * 8594333673388166145661468672 + (685321428120159091762265625 : Int) * 5500373550968426333223339950080000) * (5500373550968426333223339950080000 : Int) = (-4073643321513311151757659103098203 : Int) * 5500373550968426333223339950080000 * 8594333673388166145661468672 := rfl
  have hBridge57 : ((q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.lo)) = N3.frac (-4073643321513311151757659103098203) (5500373550968426333223339950080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109067874635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089955380917 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089955380917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8279694945739566369259 : Int) * (-1089955380917 : Int) * (11000747101936852666446679900160000 : Int) = (-9024498058460128708284096024030503 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9024498058460128708284096024030503) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1692710657129 : Int) * (8594333673388166145661468672 : Int) = (685321428120968824276484375 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.hi) = N3.frac (685321428120968824276484375) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9024498058460128708284096024030503 : Int) * 8594333673388166145661468672 + (685321428120968824276484375 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-8147286630465288613210196024030503 : Int) * 11000747101936852666446679900160000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.hi)) = N3.frac (-8147286630465288613210196024030503) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500373550968426333223339950080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-814311638640 : Int) * 5500373550968426333223339950080000 ≤ (-4073643321513311151757659103098203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5282742188587503920611213780713472 rfl
  have hInt80 : (-4073643321513311151757659103098203 : Int) * 1099511627776 < ((-814311638640 : Int)+1) * 5500373550968426333223339950080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217631362380922412612126169366527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.lo))) = N3.frac (-814311638640) 1099511627776 := root129_rdn_cert (-814311638640 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-814311637383 : Int)-1) * 11000747101936852666446679900160000 < (-8147286630465288613210196024030503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959577209382019407989677775388671 rfl
  have hInt84 : (-8147286630465288613210196024030503 : Int) * 1099511627776 ≤ (-814311637383 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6041169892554833258457002124771328 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.hi))) = N3.frac (-814311637383) 1099511627776 := root129_rup_cert (-814311637383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P04.g.lo = N3.frac (-50894477415) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-814311638640 : Int) * 68719476736 = (-50894477415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.lo))) = q11EdgeS000G029082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P04.g.hi = N3.frac (-814311637383) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-814311637383 : Int) * 1099511627776 = (-814311637383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P04AtanValue.hi))) = q11EdgeS000G029082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P04.l.lo = N3.frac (554533936559) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554533936559 : Int) * 1099511627776 = (554533936559 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.lo) = q11EdgeS000G029082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P04.l.hi = N3.frac (1109067874635) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109067874635 : Int) * 2199023255552 = (1109067874635 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P04LogValue.hi) = q11EdgeS000G029082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P04.a.lo = N3.frac (1692710657127) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692710657127 : Int) * 1099511627776 = (1692710657127 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082P04AtanValue.lo = q11EdgeS000G029082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P04.a.hi = N3.frac (1692710657129) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692710657129 : Int) * 1099511627776 = (1692710657129 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082P04AtanValue.hi = q11EdgeS000G029082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P04_exact : edge (q11EdgeS000G029082X - pinnedEdge 4) q11EdgeS000G029082Y = q11EdgeS000G029082P04 := by
  rw [q11EdgeS000G029082P04U_exact]
  exact q11EdgeS000G029082P04AtU_exact

end Li2Lean.P0.Q11Data
end
