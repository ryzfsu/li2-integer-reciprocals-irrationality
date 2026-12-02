/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082F04U : Rat := ((34980709910820266688229 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082F04LogArgument : Rat := ((1226354879469415251827125458738598171487156441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082F04AtanArgument : Rat := ((34980709910820266688229 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082F04U_exact : q11EdgeS003G022082X + frequencyEdge 4 = q11EdgeS003G022082F04U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 2 + (9 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (34980709910820266688229 : Int) * 5103156446461967605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G022082X + frequencyEdge 4) = N3.frac (34980709910820266688229) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082F04U = N3.frac (34980709910820266688229) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34980709910820266688229 : Int) * 5103156446461967605000 = (34980709910820266688229 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X + frequencyEdge 4) = q11EdgeS003G022082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082F04LogArgument_exact : q11EdgeS003G022082F04U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082F04LogArgument := by
  have hBridge1 : q11EdgeS003G022082F04U = N3.frac (34980709910820266688229) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34980709910820266688229 : Int) * (34980709910820266688229 : Int) * (26042205717066336838811277728069436025000000 : Int) = (1223650065864959230240222958738598171487156441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082F04U * q11EdgeS003G022082F04U) = N3.frac (1223650065864959230240222958738598171487156441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04U ^ 2) = (q11EdgeS003G022082F04U * q11EdgeS003G022082F04U) := pow_two q11EdgeS003G022082F04U
  have hBridge8 : (q11EdgeS003G022082F04U ^ 2) = N3.frac (1223650065864959230240222958738598171487156441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1223650065864959230240222958738598171487156441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (1226354879469415251827125458738598171487156441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082F04U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (1226354879469415251827125458738598171487156441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082F04LogArgument = N3.frac (1226354879469415251827125458738598171487156441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1226354879469415251827125458738598171487156441 : Int) * 26042205717066336838811277728069436025000000 = (1226354879469415251827125458738598171487156441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082F04U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082F04AtanArgument_exact : q11EdgeS003G022082F04U / q11EdgeS003G022082Y = q11EdgeS003G022082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G022082F04U = N3.frac (34980709910820266688229) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34980709910820266688229 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (34980709910820266688229 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082F04U / q11EdgeS003G022082Y) = N3.frac (34980709910820266688229) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082F04AtanArgument = N3.frac (34980709910820266688229) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34980709910820266688229 : Int) * 1644631753450000000000 = (34980709910820266688229 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082F04U / q11EdgeS003G022082Y) = q11EdgeS003G022082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082F04LogK : Int := 6
def q11EdgeS003G022082F04LogDown : Rat := ((404509061777 : Rat) / 549755813888)
def q11EdgeS003G022082F04LogUp : Rat := ((809018123555 : Rat) / 1099511627776)
def q11EdgeS003G022082F04LogY : Rat := ((-145246752111 : Rat) / 954264875665)
theorem q11EdgeS003G022082F04LogK_exact : logRed q11EdgeS003G022082F04LogArgument = q11EdgeS003G022082F04LogK := by
  have hBridge1 : q11EdgeS003G022082F04LogArgument = N3.frac (1226354879469415251827125458738598171487156441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5962369022682105498774531481212708626893161 : Int) * 1226354879469415251827125458738598171487156441 + (-280774233319710743978582247291006350486969288 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082F04LogArgument.num = (1226354879469415251827125458738598171487156441 : Int) ∧ q11EdgeS003G022082F04LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (5962369022682105498774531481212708626893161) (-280774233319710743978582247291006350486969288) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1226354879469415251827125458738598171487156441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1226354879469415251827125458738598171487156441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1226354879469415251827125458738598171487156441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (833350582946122778841960887298221952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1226354879469415251827125458738598171487156441 : Int) * 1 * (833350582946122778841960887298221952800000000 : Int) = (1226354879469415251827125458738598171487156441 : Int) * 26042205717066336838811277728069436025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082F04LogArgument / pow2z (5 : Int)) = N3.frac (1226354879469415251827125458738598171487156441) (833350582946122778841960887298221952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (833350582946122778841960887298221952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833350582946122778841960887298221952799999999 rfl
  have hInt41 : (4 : Int) * 833350582946122778841960887298221952800000000 < (1226354879469415251827125458738598171487156441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345662306623754640113532827022906703261469322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G022082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G022082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1226354879469415251827125458738598171487156441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G022082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G022082F04LogDown_exact : rdn (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK) = q11EdgeS003G022082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogArgument = N3.frac (1226354879469415251827125458738598171487156441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1666701165892245557683921774596443905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1226354879469415251827125458738598171487156441 : Int) * 1 * (1666701165892245557683921774596443905600000000 : Int) = (1226354879469415251827125458738598171487156441 : Int) * 26042205717066336838811277728069436025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK) = N3.frac (1226354879469415251827125458738598171487156441) (1666701165892245557683921774596443905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1666701165892245557683921774596443905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (809018123554 : Int) * 1666701165892245557683921774596443905600000000 ≤ (1226354879469415251827125458738598171487156441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048479506485010968910005102489456619072905216 rfl
  have hInt18 : (1226354879469415251827125458738598171487156441 : Int) * 1099511627776 < ((809018123554 : Int)+1) * 1666701165892245557683921774596443905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618221659407234588773916672106987286527094783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK)) = N3.frac (809018123554) 1099511627776 := root129_rdn_cert (809018123554 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F04LogDown = N3.frac (404509061777) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809018123554 : Int) * 549755813888 = (404509061777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK)) = q11EdgeS003G022082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F04LogUp_exact : rup (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK) = q11EdgeS003G022082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogArgument = N3.frac (1226354879469415251827125458738598171487156441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1666701165892245557683921774596443905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1226354879469415251827125458738598171487156441 : Int) * 1 * (1666701165892245557683921774596443905600000000 : Int) = (1226354879469415251827125458738598171487156441 : Int) * 26042205717066336838811277728069436025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK) = N3.frac (1226354879469415251827125458738598171487156441) (1666701165892245557683921774596443905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1666701165892245557683921774596443905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((809018123555 : Int)-1) * 1666701165892245557683921774596443905600000000 < (1226354879469415251827125458738598171487156441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048479506485010968910005102489456619072905215 rfl
  have hInt18 : (1226354879469415251827125458738598171487156441 : Int) * 1099511627776 ≤ (809018123555 : Int) * 1666701165892245557683921774596443905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618221659407234588773916672106987286527094784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK)) = N3.frac (809018123555) 1099511627776 := root129_rup_cert (809018123555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F04LogUp = N3.frac (809018123555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809018123555 : Int) * 1099511627776 = (809018123555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082F04LogArgument / pow2z q11EdgeS003G022082F04LogK)) = q11EdgeS003G022082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F04LogY_exact : logCoordinate q11EdgeS003G022082F04LogDown = q11EdgeS003G022082F04LogY := by
  have hBridge1 : q11EdgeS003G022082F04LogDown = N3.frac (404509061777) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((404509061777 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-145246752111 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082F04LogDown - (1 : Rat)) = N3.frac (-145246752111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((404509061777 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (954264875665 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082F04LogDown + (1 : Rat)) = N3.frac (954264875665) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-145246752111 : Int) * 549755813888 * (954264875665 : Int) = (-145246752111 : Int) * 549755813888 * (954264875665 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082F04LogDown - (1 : Rat)) / (q11EdgeS003G022082F04LogDown + (1 : Rat))) = N3.frac (-145246752111) (954264875665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082F04LogDown = ((q11EdgeS003G022082F04LogDown - (1 : Rat)) / (q11EdgeS003G022082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082F04LogDown = N3.frac (-145246752111) (954264875665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt23 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-145246752111 : Int) * 954264875665 = (-145246752111 : Int) * 954264875665 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082F04LogDown = q11EdgeS003G022082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082F04LogH0 : Rat := ((48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132 : Rat) / 48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125)
def q11EdgeS003G022082F04LogH1 : Rat := ((53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701 : Rat) / 158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375)
def q11EdgeS003G022082F04LogH2 : Rat := ((11824752287107532265466101093507019063243624678970847473543244721710691552 : Rat) / 58143926616552567415935968232940870827386320678866205247754616790472078125)
def q11EdgeS003G022082F04LogH3 : Rat := ((9289022274527435640489077750613609150618853156087 : Rat) / 63850820151009325074410378573382726781704034698125)
def q11EdgeS003G022082F04LogH4 : Rat := ((10206705553196465547721364 : Rat) / 90151523839865853010030275)
def q11EdgeS003G022082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F04LogP1 : Rat := ((21096618998794282956321 : Rat) / 910621452927937909192225)
def q11EdgeS003G022082F04LogP2 : Rat := ((445067333180287893816849310987418027593855041 : Rat) / 829231430532588637330004916537438010152000450625)
def q11EdgeS003G022082F04LogP3 : Rat := ((9389415956913966736966292469863106907157068784610566854258608664161 : Rat) / 755115930085098278129038548479751569186835333491768899321488529746390625)
def q11EdgeS003G022082F04LogP4 : Rat := ((198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681 : Rat) / 687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625)
def q11EdgeS003G022082F04LogP5 : Rat := ((4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601 : Rat) / 626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625)
def q11EdgeS003G022082F04LogP6 : Rat := ((88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921 : Rat) / 570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625)
theorem q11EdgeS003G022082F04LogH6_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 6 0 = q11EdgeS003G022082F04LogH6 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082F04LogH5_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 5 1 = q11EdgeS003G022082F04LogH5 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21096618998794282956321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 910621452927937909192225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH6)) = q11EdgeS003G022082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 5 0 q11EdgeS003G022082F04LogH6 q11EdgeS003G022082F04LogH5 q11EdgeS003G022082F04LogH6_exact hBridge32
theorem q11EdgeS003G022082F04LogH4_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 4 2 = q11EdgeS003G022082F04LogH4 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH4 = N3.frac (10206705553196465547721364) (90151523839865853010030275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10016835982207317001114475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21096618998794282956321 : Int) * (1 : Int) * (10016835982207317001114475 : Int) = (21096618998794282956321 : Int) * 910621452927937909192225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH5) = N3.frac (21096618998794282956321) (10016835982207317001114475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10016835982207317001114475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90151523839865853010030275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10016835982207317001114475 + (21096618998794282956321 : Int) * 9) * (90151523839865853010030275 : Int) = (10206705553196465547721364 : Int) * 9 * 10016835982207317001114475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH5)) = N3.frac (10206705553196465547721364) (90151523839865853010030275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90151523839865853010030275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90151523839865853010030275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10206705553196465547721364 : Int) * 90151523839865853010030275 = (10206705553196465547721364 : Int) * 90151523839865853010030275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH5)) = q11EdgeS003G022082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 4 1 q11EdgeS003G022082F04LogH5 q11EdgeS003G022082F04LogH4 q11EdgeS003G022082F04LogH5_exact hBridge32
theorem q11EdgeS003G022082F04LogH3_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 3 3 = q11EdgeS003G022082F04LogH3 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH3 = N3.frac (9289022274527435640489077750613609150618853156087) (63850820151009325074410378573382726781704034698125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F04LogH4 = N3.frac (10206705553196465547721364) (90151523839865853010030275) := rfl
  have hInt19 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90151523839865853010030275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9121545735858475010630054081911818111672004956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21096618998794282956321 : Int) * (10206705553196465547721364 : Int) * (9121545735858475010630054081911818111672004956875 : Int) = (23925219809851518551289095528827291278121171316 : Int) * 910621452927937909192225 * 90151523839865853010030275 := rfl
  have hBridge23 : ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH4) = N3.frac (23925219809851518551289095528827291278121171316) (9121545735858475010630054081911818111672004956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9121545735858475010630054081911818111672004956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63850820151009325074410378573382726781704034698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9121545735858475010630054081911818111672004956875 + (23925219809851518551289095528827291278121171316 : Int) * 7) * (63850820151009325074410378573382726781704034698125 : Int) = (9289022274527435640489077750613609150618853156087 : Int) * 7 * 9121545735858475010630054081911818111672004956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH4)) = N3.frac (9289022274527435640489077750613609150618853156087) (63850820151009325074410378573382726781704034698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63850820151009325074410378573382726781704034698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63850820151009325074410378573382726781704034698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9289022274527435640489077750613609150618853156087 : Int) * 63850820151009325074410378573382726781704034698125 = (9289022274527435640489077750613609150618853156087 : Int) * 63850820151009325074410378573382726781704034698125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH4)) = q11EdgeS003G022082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 3 2 q11EdgeS003G022082F04LogH4 q11EdgeS003G022082F04LogH3 q11EdgeS003G022082F04LogH4_exact hBridge32
theorem q11EdgeS003G022082F04LogH2_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 2 4 = q11EdgeS003G022082F04LogH2 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH2 = N3.frac (11824752287107532265466101093507019063243624678970847473543244721710691552) (58143926616552567415935968232940870827386320678866205247754616790472078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F04LogH3 = N3.frac (9289022274527435640489077750613609150618853156087) (63850820151009325074410378573382726781704034698125) := rfl
  have hInt19 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63850820151009325074410378573382726781704034698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21096618998794282956321 : Int) * (9289022274527435640489077750613609150618853156087 : Int) * (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) = (195966963797018782278907446918844897766360543197606423992321363616275927 : Int) * 910621452927937909192225 * 63850820151009325074410378573382726781704034698125 := rfl
  have hBridge23 : ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH3) = N3.frac (195966963797018782278907446918844897766360543197606423992321363616275927) (58143926616552567415935968232940870827386320678866205247754616790472078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58143926616552567415935968232940870827386320678866205247754616790472078125 + (195966963797018782278907446918844897766360543197606423992321363616275927 : Int) * 5) * (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) = (11824752287107532265466101093507019063243624678970847473543244721710691552 : Int) * 5 * 58143926616552567415935968232940870827386320678866205247754616790472078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH3)) = N3.frac (11824752287107532265466101093507019063243624678970847473543244721710691552) (58143926616552567415935968232940870827386320678866205247754616790472078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11824752287107532265466101093507019063243624678970847473543244721710691552 : Int) * 58143926616552567415935968232940870827386320678866205247754616790472078125 = (11824752287107532265466101093507019063243624678970847473543244721710691552 : Int) * 58143926616552567415935968232940870827386320678866205247754616790472078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH3)) = q11EdgeS003G022082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 2 3 q11EdgeS003G022082F04LogH3 q11EdgeS003G022082F04LogH2 q11EdgeS003G022082F04LogH3_exact hBridge32
theorem q11EdgeS003G022082F04LogH1_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 1 5 = q11EdgeS003G022082F04LogH1 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH1 = N3.frac (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701) (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F04LogH2 = N3.frac (11824752287107532265466101093507019063243624678970847473543244721710691552) (58143926616552567415935968232940870827386320678866205247754616790472078125) := rfl
  have hInt19 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58143926616552567415935968232940870827386320678866205247754616790472078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52947106934500499871417449821698462934472840791307790777185231362304565901041520010745635842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21096618998794282956321 : Int) * (11824752287107532265466101093507019063243624678970847473543244721710691552 : Int) * (52947106934500499871417449821698462934472840791307790777185231362304565901041520010745635842578125 : Int) = (249462293756228914864897404556110062167533821864075282175981438261665700706040451914395919700192 : Int) * 910621452927937909192225 * 58143926616552567415935968232940870827386320678866205247754616790472078125 := rfl
  have hBridge23 : ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH2) = N3.frac (249462293756228914864897404556110062167533821864075282175981438261665700706040451914395919700192) (52947106934500499871417449821698462934472840791307790777185231362304565901041520010745635842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52947106934500499871417449821698462934472840791307790777185231362304565901041520010745635842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52947106934500499871417449821698462934472840791307790777185231362304565901041520010745635842578125 + (249462293756228914864897404556110062167533821864075282175981438261665700706040451914395919700192 : Int) * 3) * (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 : Int) = (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701 : Int) * 3 * 52947106934500499871417449821698462934472840791307790777185231362304565901041520010745635842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH2)) = N3.frac (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701) (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701 : Int) * 158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 = (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701 : Int) * 158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH2)) = q11EdgeS003G022082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 1 4 q11EdgeS003G022082F04LogH2 q11EdgeS003G022082F04LogH1 q11EdgeS003G022082F04LogH2_exact hBridge32
theorem q11EdgeS003G022082F04LogH0_exact : hsum (q11EdgeS003G022082F04LogY ^ 2) 0 6 = q11EdgeS003G022082F04LogH0 := by
  have hBridge1 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt2 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge6 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge8 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F04LogH0 = N3.frac (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132) (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F04LogH1 = N3.frac (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701) (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375) := rfl
  have hInt19 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21096618998794282956321 : Int) * (53695493815769186616012142035366793120975442256900016623713175677089563003159641366488823601678701 : Int) * (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) = (377597791661132383305158069711979048555263039328696822587131390952332044803044517683459474519444845079502811856219673007 : Int) * 910621452927937909192225 * 158841320803501499614252349465095388803418522373923372331555694086913697703124560032236907527734375 := rfl
  have hBridge23 : ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH1) = N3.frac (377597791661132383305158069711979048555263039328696822587131390952332044803044517683459474519444845079502811856219673007) (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 + (377597791661132383305158069711979048555263039328696822587131390952332044803044517683459474519444845079502811856219673007 : Int) * 1) * (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) = (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132 : Int) * 1 * 48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH1)) = N3.frac (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132) (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132 : Int) * 48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 = (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132 : Int) * 48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F04LogY ^ 2) * q11EdgeS003G022082F04LogH1)) = q11EdgeS003G022082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 0 5 q11EdgeS003G022082F04LogH1 q11EdgeS003G022082F04LogH0 q11EdgeS003G022082F04LogH1_exact hBridge32
theorem q11EdgeS003G022082F04LogP0_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F04LogP0 := by
  have hBridge1 : q11EdgeS003G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082F04LogP1_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F04LogP1 := by
  have hBridge1 : q11EdgeS003G022082F04LogP1 = N3.frac (21096618998794282956321) (910621452927937909192225) := rfl
  have hBridge2 : q11EdgeS003G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt4 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge8 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge10 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21096618998794282956321 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 1 * 910621452927937909192225 := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogP0 * (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21096618998794282956321 : Int) * 910621452927937909192225 = (21096618998794282956321 : Int) * 910621452927937909192225 := rfl
  have hBridge19 : (q11EdgeS003G022082F04LogP0 * (q11EdgeS003G022082F04LogY ^ 2)) = q11EdgeS003G022082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 0 q11EdgeS003G022082F04LogP0 q11EdgeS003G022082F04LogP1 q11EdgeS003G022082F04LogP0_exact hBridge19
theorem q11EdgeS003G022082F04LogP2_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F04LogP2 := by
  have hBridge1 : q11EdgeS003G022082F04LogP2 = N3.frac (445067333180287893816849310987418027593855041) (829231430532588637330004916537438010152000450625) := rfl
  have hBridge2 : q11EdgeS003G022082F04LogP1 = N3.frac (21096618998794282956321) (910621452927937909192225) := rfl
  have hBridge3 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt4 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge8 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge10 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge9.trans hBridge8
  have hInt11 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (829231430532588637330004916537438010152000450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21096618998794282956321 : Int) * (21096618998794282956321 : Int) * (829231430532588637330004916537438010152000450625 : Int) = (445067333180287893816849310987418027593855041 : Int) * 910621452927937909192225 * 910621452927937909192225 := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogP1 * (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (445067333180287893816849310987418027593855041) (829231430532588637330004916537438010152000450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829231430532588637330004916537438010152000450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (829231430532588637330004916537438010152000450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (445067333180287893816849310987418027593855041 : Int) * 829231430532588637330004916537438010152000450625 = (445067333180287893816849310987418027593855041 : Int) * 829231430532588637330004916537438010152000450625 := rfl
  have hBridge19 : (q11EdgeS003G022082F04LogP1 * (q11EdgeS003G022082F04LogY ^ 2)) = q11EdgeS003G022082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 1 q11EdgeS003G022082F04LogP1 q11EdgeS003G022082F04LogP2 q11EdgeS003G022082F04LogP1_exact hBridge19
theorem q11EdgeS003G022082F04LogP3_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F04LogP3 := by
  have hBridge1 : q11EdgeS003G022082F04LogP3 = N3.frac (9389415956913966736966292469863106907157068784610566854258608664161) (755115930085098278129038548479751569186835333491768899321488529746390625) := rfl
  have hBridge2 : q11EdgeS003G022082F04LogP2 = N3.frac (445067333180287893816849310987418027593855041) (829231430532588637330004916537438010152000450625) := rfl
  have hBridge3 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt4 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge8 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge10 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge9.trans hBridge8
  have hInt11 : (829231430532588637330004916537438010152000450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (755115930085098278129038548479751569186835333491768899321488529746390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (445067333180287893816849310987418027593855041 : Int) * (21096618998794282956321 : Int) * (755115930085098278129038548479751569186835333491768899321488529746390625 : Int) = (9389415956913966736966292469863106907157068784610566854258608664161 : Int) * 829231430532588637330004916537438010152000450625 * 910621452927937909192225 := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogP2 * (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (9389415956913966736966292469863106907157068784610566854258608664161) (755115930085098278129038548479751569186835333491768899321488529746390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (755115930085098278129038548479751569186835333491768899321488529746390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (755115930085098278129038548479751569186835333491768899321488529746390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9389415956913966736966292469863106907157068784610566854258608664161 : Int) * 755115930085098278129038548479751569186835333491768899321488529746390625 = (9389415956913966736966292469863106907157068784610566854258608664161 : Int) * 755115930085098278129038548479751569186835333491768899321488529746390625 := rfl
  have hBridge19 : (q11EdgeS003G022082F04LogP2 * (q11EdgeS003G022082F04LogY ^ 2)) = q11EdgeS003G022082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 2 q11EdgeS003G022082F04LogP2 q11EdgeS003G022082F04LogP3 q11EdgeS003G022082F04LogP2_exact hBridge19
theorem q11EdgeS003G022082F04LogP4_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F04LogP4 := by
  have hBridge1 : q11EdgeS003G022082F04LogP4 = N3.frac (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681) (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625) := rfl
  have hBridge2 : q11EdgeS003G022082F04LogP3 = N3.frac (9389415956913966736966292469863106907157068784610566854258608664161) (755115930085098278129038548479751569186835333491768899321488529746390625) := rfl
  have hBridge3 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt4 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge8 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge10 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge9.trans hBridge8
  have hInt11 : (755115930085098278129038548479751569186835333491768899321488529746390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9389415956913966736966292469863106907157068784610566854258608664161 : Int) * (21096618998794282956321 : Int) * (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 : Int) = (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681 : Int) * 755115930085098278129038548479751569186835333491768899321488529746390625 * 910621452927937909192225 := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogP3 * (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681) (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681 : Int) * 687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 = (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681 : Int) * 687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 := rfl
  have hBridge19 : (q11EdgeS003G022082F04LogP3 * (q11EdgeS003G022082F04LogY ^ 2)) = q11EdgeS003G022082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 3 q11EdgeS003G022082F04LogP3 q11EdgeS003G022082F04LogP4 q11EdgeS003G022082F04LogP3_exact hBridge19
theorem q11EdgeS003G022082F04LogP5_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F04LogP5 := by
  have hBridge1 : q11EdgeS003G022082F04LogP5 = N3.frac (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601) (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625) := rfl
  have hBridge2 : q11EdgeS003G022082F04LogP4 = N3.frac (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681) (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625) := rfl
  have hBridge3 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt4 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge8 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge10 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge9.trans hBridge8
  have hInt11 : (687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198084931064213393179008351265031008214724428843794846196834488179082495169112023721111681 : Int) * (21096618998794282956321 : Int) * (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 : Int) = (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601 : Int) * 687624765383123374953473374307772245902244685601399880223184822887072284429110649490203062890625 * 910621452927937909192225 := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogP4 * (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601) (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601 : Int) * 626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 = (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601 : Int) * 626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 := rfl
  have hBridge19 : (q11EdgeS003G022082F04LogP4 * (q11EdgeS003G022082F04LogY ^ 2)) = q11EdgeS003G022082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 4 q11EdgeS003G022082F04LogP4 q11EdgeS003G022082F04LogP5 q11EdgeS003G022082F04LogP4_exact hBridge19
theorem q11EdgeS003G022082F04LogP6_exact : (q11EdgeS003G022082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F04LogP6 := by
  have hBridge1 : q11EdgeS003G022082F04LogP6 = N3.frac (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921) (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625) := rfl
  have hBridge2 : q11EdgeS003G022082F04LogP5 = N3.frac (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601) (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625) := rfl
  have hBridge3 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hInt4 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge8 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge10 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge9.trans hBridge8
  have hInt11 : (626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4178922320064140113114636100719135990563786298273228082395014085134083394536744514761294842109947303205285885601 : Int) * (21096618998794282956321 : Int) * (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 : Int) = (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921 : Int) * 626165862922412231093682115524603003441563025348704524093347044498670265522060632031901437596264995449876341967275390625 * 910621452927937909192225 := rfl
  have hBridge15 : (q11EdgeS003G022082F04LogP5 * (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921) (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921 : Int) * 570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 = (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921 : Int) * 570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 := rfl
  have hBridge19 : (q11EdgeS003G022082F04LogP5 * (q11EdgeS003G022082F04LogY ^ 2)) = q11EdgeS003G022082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04LogY ^ 2) 5 q11EdgeS003G022082F04LogP5 q11EdgeS003G022082F04LogP6 q11EdgeS003G022082F04LogP5_exact hBridge19
def q11EdgeS003G022082F04LogPositive : QI := ⟨((4235410068445 : Rat) / 1099511627776), ((4235410068553 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082F04LogPositive_exact : logPos q11EdgeS003G022082F04LogArgument q11EdgeS003G022082F04LogK = q11EdgeS003G022082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082F04LogArgument q11EdgeS003G022082F04LogK q11EdgeS003G022082F04LogDown q11EdgeS003G022082F04LogUp q11EdgeS003G022082F04LogY q11EdgeS003G022082F04LogH0 q11EdgeS003G022082F04LogP6 q11EdgeS003G022082F04LogPositive
    q11EdgeS003G022082F04LogDown_exact q11EdgeS003G022082F04LogUp_exact q11EdgeS003G022082F04LogY_exact q11EdgeS003G022082F04LogH0_exact q11EdgeS003G022082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04LogDown = N3.frac (404509061777) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082F04LogUp = N3.frac (809018123555) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F04LogY = N3.frac (-145246752111) (954264875665) := rfl
  have hBridge7 : q11EdgeS003G022082F04LogH0 = N3.frac (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132) (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125) := rfl
  have hBridge8 : q11EdgeS003G022082F04LogP6 = N3.frac (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921) (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (404509061777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404509061776 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (954264875665 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954264875664 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-145246752111 : Int) * 1 < (0 : Int) * 954264875665 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145246752110 rfl
  have hBridge16 : q11EdgeS003G022082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082F04LogY) = N3.frac (145246752111) (954264875665) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-145246752111) (954264875665))
  have hInt18 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-145246752111 : Int) * (48592369236686874177518680965106410313555615991178945177774853817349942490001713184139870169431849494719981143336424751132 : Int) * (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) = (-7057883809007240700589502863210505019550066338882675812878723018977889167785384930822084219251191413267853704484780045304674470639652 : Int) * 954264875665 * 48214771445025741794213522895394431265000352951850248355187722426397610445198668666456410694912404649640478331480205078125 := rfl
  have hBridge22 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0) = N3.frac (-7057883809007240700589502863210505019550066338882675812878723018977889167785384930822084219251191413267853704484780045304674470639652) (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7057883809007240700589502863210505019550066338882675812878723018977889167785384930822084219251191413267853704484780045304674470639652 : Int) * (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) = (-14115767618014481401179005726421010039100132677765351625757446037955778335570769861644168438502382826535707408969560090609348941279304 : Int) * 1 * 46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) = N3.frac (-14115767618014481401179005726421010039100132677765351625757446037955778335570769861644168438502382826535707408969560090609348941279304) (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544121896868501668049099109523294060619438805263999940104012981383341353277327186895164761481101330608967060346462177863091826875018789079341904312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145246752111 : Int) * (88161132011950621663484458297671422305926829999644913098357496187609922680150948675476624654583806572396518373502727080167136885833921 : Int) * (544121896868501668049099109523294060619438805263999940104012981383341353277327186895164761481101330608967060346462177863091826875018789079341904312744140625 : Int) = (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * 954264875665 * 570200067868283030868856924022802585230096713017950729819197993694963033686194065870700425473677366222844167672283658518839639738380215087890625 := rfl
  have hBridge32 : ((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) = N3.frac (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231) (544121896868501668049099109523294060619438805263999940104012981383341353277327186895164761481101330608967060346462177863091826875018789079341904312744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (954264875665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-145246752111 : Int) * (-145246752111 : Int) * (910621452927937909192225 : Int) = (21096618998794282956321 : Int) * 954264875665 * 954264875665 := rfl
  have hBridge37 : (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) = N3.frac (21096618998794282956321) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082F04LogY ^ 2) = (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogY) := pow_two q11EdgeS003G022082F04LogY
  have hBridge39 : (q11EdgeS003G022082F04LogY ^ 2) = N3.frac (21096618998794282956321) (910621452927937909192225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 910621452927937909192225 - (21096618998794282956321 : Int) * 1) * (910621452927937909192225 : Int) = (889524833929143626235904 : Int) * 1 * 910621452927937909192225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2)) = N3.frac (889524833929143626235904) (910621452927937909192225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (544121896868501668049099109523294060619438805263999940104012981383341353277327186895164761481101330608967060346462177863091826875018789079341904312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (910621452927937909192225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (531516074426885615249717672577410961008736573980964197783775603383262814186623555619070848727731968632745293774228291802262440552326897610627481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (889524833929143626235904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * 910621452927937909192225 * (531516074426885615249717672577410961008736573980964197783775603383262814186623555619070848727731968632745293774228291802262440552326897610627481600000000000 : Int) = (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * 544121896868501668049099109523294060619438805263999940104012981383341353277327186895164761481101330608967060346462177863091826875018789079341904312744140625 * (889524833929143626235904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))) = N3.frac (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231) (531516074426885615249717672577410961008736573980964197783775603383262814186623555619070848727731968632745293774228291802262440552326897610627481600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (531516074426885615249717672577410961008736573980964197783775603383262814186623555619070848727731968632745293774228291802262440552326897610627481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * (265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 : Int) = (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * 1 * 531516074426885615249717672577410961008736573980964197783775603383262814186623555619070848727731968632745293774228291802262440552326897610627481600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2)))) = N3.frac (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231) (265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G022082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G022082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((809018123555 : Int) * 549755813888 - (404509061777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G022082F04LogUp - q11EdgeS003G022082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809018123554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (404509061777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (809018123554 : Int) = (1 : Int) * 1099511627776 * (404509061777 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082F04LogUp - q11EdgeS003G022082F04LogDown) / q11EdgeS003G022082F04LogDown) = N3.frac (1) (809018123554) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4092673773087019237422826078846064399767271619653424322935072146051123669237001378266845535203536158472138762061557846877420792252917111601831608320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14115767618014481401179005726421010039100132677765351625757446037955778335570769861644168438502382826535707408969560090609348941279304 : Int) * 265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 - (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * 46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125) * (4092673773087019237422826078846064399767271619653424322935072146051123669237001378266845535203536158472138762061557846877420792252917111601831608320000000000 : Int) = (-1255632584816870305709408583534838784943608413879104176724365605962211860780499960368236714069535004326322707548122301106579104874272436054947335073418914439 : Int) * 46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 * 265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) = N3.frac (-1255632584816870305709408583534838784943608413879104176724365605962211860780499960368236714069535004326322707548122301106579104874272436054947335073418914439) (4092673773087019237422826078846064399767271619653424322935072146051123669237001378266845535203536158472138762061557846877420792252917111601831608320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4092673773087019237422826078846064399767271619653424322935072146051123669237001378266845535203536158472138762061557846877420792252917111601831608320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1255632584816870305709408583534838784943608413879104176724365605962211860780499960368236714069535004326322707548122301106579104874272436054947335073418914439 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4092673773087019237422826078846064399767271619653424322935072146051123669237001378266845535203536158472138762061557846877420792252917111601831608320000000000) * (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 : Int) = (769790973426979211998398271804225526274759359116410031402884687777633368980843238655815308281997147252157615398984973500540388588452625818466578576087179380324165493 : Int) * 4092673773087019237422826078846064399767271619653424322935072146051123669237001378266845535203536158472138762061557846877420792252917111601831608320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogK : Rat) * L2.lo)) = N3.frac (769790973426979211998398271804225526274759359116410031402884687777633368980843238655815308281997147252157615398984973500540388588452625818466578576087179380324165493) (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14115767618014481401179005726421010039100132677765351625757446037955778335570769861644168438502382826535707408969560090609348941279304 : Int) * 265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 + (12805118087164938634328473574862998124197750283062462910819268210020405989087761582328437085979325153095649679395607510995522955705324031002157231 : Int) * 46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125) * (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 : Int) = (-6278162922112363343123642367987608994189140358269067340030208741544891999559357279521668286669095710390797464163881454905971967678051645096116774592762358621 : Int) * 46009662878203881875979561442235197752228950475778492978362582698960847845340612851219558107922762071055338941941084554285654736328125 * 265758037213442807624858836288705480504368286990482098891887801691631407093311777809535424363865984316372646887114145901131220276163448805313740800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) = N3.frac (-6278162922112363343123642367987608994189140358269067340030208741544891999559357279521668286669095710390797464163881454905971967678051645096116774592762358621) (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809018123554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6278162922112363343123642367987608994189140358269067340030208741544891999559357279521668286669095710390797464163881454905971967678051645096116774592762358621 : Int) * 809018123554 + (1 : Int) * 20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000) * (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 : Int) = (-6278162922087069263461322892291278838111211044030870085195281091307166184734124350922606526902492789969792676760467450558857445960364909258103744192762358621 : Int) * 20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 * 809018123554 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogUp - q11EdgeS003G022082F04LogDown) / q11EdgeS003G022082F04LogDown)) = N3.frac (-6278162922087069263461322892291278838111211044030870085195281091307166184734124350922606526902492789969792676760467450558857445960364909258103744192762358621) (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6278162922087069263461322892291278838111211044030870085195281091307166184734124350922606526902492789969792676760467450558857445960364909258103744192762358621 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000) * (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 : Int) = (769790973446483921619575031946564644084617911926273632285888253081280789379831789586480452359363282730769199647385853771323613600882743068690753917316864213547358347 : Int) * 20463368865435096187114130394230321998836358098267121614675360730255618346185006891334227676017680792360693810307789234387103961264585558009158041600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogUp - q11EdgeS003G022082F04LogDown) / q11EdgeS003G022082F04LogDown)) + ((q11EdgeS003G022082F04LogK : Rat) * L2.hi)) = N3.frac (769790973446483921619575031946564644084617911926273632285888253081280789379831789586480452359363282730769199647385853771323613600882743068690753917316864213547358347) (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4235410068445 : Int) * 199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 ≤ (769790973426979211998398271804225526274759359116410031402884687777633368980843238655815308281997147252157615398984973500540388588452625818466578576087179380324165493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50111797054143071622350111774351386883136417009491531866141965159063168794038955709708018804982069013064648734421298644471697655989718280243989344726187757239533568 rfl
  have hInt115 : (769790973426979211998398271804225526274759359116410031402884687777633368980843238655815308281997147252157615398984973500540388588452625818466578576087179380324165493 : Int) * 1099511627776 < ((4235410068445 : Int)+1) * 199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149725789522371539579936317856804101386749892543898327652172104472339354117924002213477798343628094974832751756865705597589864465734750059689194655273812242760466431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogK : Rat) * L2.lo))) = N3.frac (4235410068445) 1099511627776 := root129_rdn_cert (4235410068445 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4235410068553 : Int)-1) * 199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 < (769790973446483921619575031946564644084617911926273632285888253081280789379831789586480452359363282730769199647385853771323613600882743068690753917316864213547358347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113145058245347537702903020558123602294087730200817582431427427474282234977114736819230882730462351717456187686859232595800601871991736250084317813418047374750646271 rfl
  have hInt119 : (769790973446483921619575031946564644084617911926273632285888253081280789379831789586480452359363282730769199647385853771323613600882743068690753917316864213547358347 : Int) * 1099511627776 ≤ (4235410068553 : Int) * 199837586576514611202286429631155488269886309553389859518314069631402522911962957923185817148610163987897400491287004242061562121724468339933184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86692528331167073499383409073031885975798579352572277086886642157120287934848221103954934418147812270441212804427771646260960249732732089848866186581952625249353728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogUp - q11EdgeS003G022082F04LogDown) / q11EdgeS003G022082F04LogDown)) + ((q11EdgeS003G022082F04LogK : Rat) * L2.hi))) = N3.frac (4235410068553) 1099511627776 := root129_rup_cert (4235410068553 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082F04LogPositive.lo = N3.frac (4235410068445) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082F04LogPositive.hi = N3.frac (4235410068553) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4235410068445 : Int) * 1099511627776 = (4235410068445 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogK : Rat) * L2.lo))) = q11EdgeS003G022082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4235410068553 : Int) * 1099511627776 = (4235410068553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082F04LogY * q11EdgeS003G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F04LogY) * q11EdgeS003G022082F04LogP6) / ((1 : Rat) - (q11EdgeS003G022082F04LogY ^ 2))))) + ((q11EdgeS003G022082F04LogUp - q11EdgeS003G022082F04LogDown) / q11EdgeS003G022082F04LogDown)) + ((q11EdgeS003G022082F04LogK : Rat) * L2.hi))) = q11EdgeS003G022082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082F04LogValue : QI := ⟨((4235410068445 : Rat) / 1099511627776), ((4235410068553 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082F04LogValue_exact : logI q11EdgeS003G022082F04LogArgument = q11EdgeS003G022082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082F04LogArgument q11EdgeS003G022082F04LogK q11EdgeS003G022082F04LogPositive q11EdgeS003G022082F04LogValue q11EdgeS003G022082F04LogK_exact q11EdgeS003G022082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04LogArgument = N3.frac (1226354879469415251827125458738598171487156441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (1226354879469415251827125458738598171487156441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1226354879469415251827125458738598171487156440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F04LogPositive.lo = N3.frac (4235410068445) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082F04LogPositive.hi = N3.frac (4235410068553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082F04LogValue.lo = N3.frac (4235410068445) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082F04LogValue.hi = N3.frac (4235410068553) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4235410068445 : Int) * 1099511627776 = (4235410068445 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082F04LogPositive.lo = q11EdgeS003G022082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4235410068553 : Int) * 1099511627776 = (4235410068553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082F04LogPositive.hi = q11EdgeS003G022082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082F04AtanMagnitude : Rat := ((34980709910820266688229 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082F04AtanReduced : Rat := ((1644631753450000000000 : Rat) / 34980709910820266688229)
def q11EdgeS003G022082F04AtanRatio : Rat := ((1644631753450000000000 : Rat) / 34980709910820266688229)
def q11EdgeS003G022082F04AtanDown : Rat := ((25846984537 : Rat) / 549755813888)
def q11EdgeS003G022082F04AtanUp : Rat := ((51693969075 : Rat) / 1099511627776)
def q11EdgeS003G022082F04AtanIndex : Nat := 0
theorem q11EdgeS003G022082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082F04AtanArgument = q11EdgeS003G022082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082F04AtanArgument = N3.frac (34980709910820266688229) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (34980709910820266688229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34980709910820266688229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082F04AtanMagnitude = N3.frac (34980709910820266688229) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34980709910820266688229 : Int) * 1644631753450000000000 = (34980709910820266688229 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082F04AtanArgument = q11EdgeS003G022082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082F04AtanMagnitude = q11EdgeS003G022082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G022082F04AtanMagnitude = N3.frac (34980709910820266688229) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (34980709910820266688229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33336078157370266688228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (34980709910820266688229 : Int) = (1644631753450000000000 : Int) * 1 * (34980709910820266688229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082F04AtanMagnitude) = N3.frac (1644631753450000000000) (34980709910820266688229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082F04AtanReduced = N3.frac (1644631753450000000000) (34980709910820266688229) := rfl
  have hInt14 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 34980709910820266688229 = (1644631753450000000000 : Int) * 34980709910820266688229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082F04AtanMagnitude) = q11EdgeS003G022082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082F04AtanIndex_exact : atIdx q11EdgeS003G022082F04AtanReduced = q11EdgeS003G022082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G022082F04AtanReduced = N3.frac (1644631753450000000000) (34980709910820266688229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34980709910820266688229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34980709910820266688228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1644631753450000000000 : Int) * 8 < (1 : Int) * 34980709910820266688229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21823655883220266688228 rfl
  have hBridge13 : q11EdgeS003G022082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G022082F04AtanIndex]
theorem q11EdgeS003G022082F04AtanRatio_exact : (q11EdgeS003G022082F04AtanReduced - (q11EdgeS003G022082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082F04AtanReduced * ((q11EdgeS003G022082F04AtanIndex : Rat) / 4)) = q11EdgeS003G022082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G022082F04AtanReduced = N3.frac (1644631753450000000000) (34980709910820266688229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G022082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G022082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G022082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 1 - (0 : Int) * 34980709910820266688229) * (34980709910820266688229 : Int) = (1644631753450000000000 : Int) * 34980709910820266688229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G022082F04AtanReduced - ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1644631753450000000000) (34980709910820266688229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34980709910820266688229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G022082F04AtanReduced * ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082F04AtanReduced * ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1644631753450000000000 : Int) * 1 * (34980709910820266688229 : Int) = (1644631753450000000000 : Int) * 34980709910820266688229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F04AtanReduced - ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F04AtanReduced * ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1644631753450000000000) (34980709910820266688229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082F04AtanRatio = N3.frac (1644631753450000000000) (34980709910820266688229) := rfl
  have hInt35 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34980709910820266688229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1644631753450000000000 : Int) * 34980709910820266688229 = (1644631753450000000000 : Int) * 34980709910820266688229 := rfl
  have hBridge38 : ((q11EdgeS003G022082F04AtanReduced - ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F04AtanReduced * ((q11EdgeS003G022082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082F04AtanDown_exact : rdn q11EdgeS003G022082F04AtanRatio = q11EdgeS003G022082F04AtanDown := by
  have hBridge1 : q11EdgeS003G022082F04AtanRatio = N3.frac (1644631753450000000000) (34980709910820266688229) := rfl
  have hInt2 : 0 < (34980709910820266688229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51693969074 : Int) * 34980709910820266688229 ≤ (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11398439673457674170054 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 < ((51693969074 : Int)+1) * 34980709910820266688229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23582270237362592518174 rfl
  have hBridge5 : (rdn q11EdgeS003G022082F04AtanRatio) = N3.frac (51693969074) 1099511627776 := root129_rdn_cert (51693969074 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51693969074 : Int) * 549755813888 = (25846984537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082F04AtanRatio) = q11EdgeS003G022082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082F04AtanUp_exact : rup q11EdgeS003G022082F04AtanRatio = q11EdgeS003G022082F04AtanUp := by
  have hBridge1 : q11EdgeS003G022082F04AtanRatio = N3.frac (1644631753450000000000) (34980709910820266688229) := rfl
  have hInt2 : 0 < (34980709910820266688229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51693969075 : Int)-1) * 34980709910820266688229 < (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11398439673457674170053 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 ≤ (51693969075 : Int) * 34980709910820266688229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23582270237362592518175 rfl
  have hBridge5 : (rup q11EdgeS003G022082F04AtanRatio) = N3.frac (51693969075) 1099511627776 := root129_rup_cert (51693969075 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F04AtanUp = N3.frac (51693969075) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51693969075 : Int) * 1099511627776 = (51693969075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082F04AtanRatio) = q11EdgeS003G022082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082F04AtanH0 : Rat := ((793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527 : Rat) / (315 * 2 ^ 390))
def q11EdgeS003G022082F04AtanH1 : Rat := ((874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057 : Rat) / (315 * 2 ^ 312))
def q11EdgeS003G022082F04AtanH2 : Rat := ((1736498721998360709792642357015763142689579791383776925464662566330916767 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G022082F04AtanH3 : Rat := ((820683851951014591733797420442180995654367324285 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G022082F04AtanH4 : Rat := ((301684854950302452409333 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G022082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F04AtanP1 : Rat := ((668066609655917104369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082F04AtanP2 : Rat := ((446312994937151512832021077245813638888161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082F04AtanP3 : Rat := ((298166809373041306578340885129944788867014405162978575755475409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082F04AtanP4 : Rat := ((199195289449769831925630450116714484082245101817876346297321940602233217868265961921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082F04AtanP5 : Rat := ((133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082F04AtanP6 : Rat := ((88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082F04AtanH6_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 6 0 = q11EdgeS003G022082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082F04AtanH5_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 5 1 = q11EdgeS003G022082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-668066609655917104369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH6)) = q11EdgeS003G022082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F04AtanDown ^ 2) 5 0 q11EdgeS003G022082F04AtanH6 q11EdgeS003G022082F04AtanH5 q11EdgeS003G022082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b59fd5c2d1a615e0 : q11EdgeS003G022082F04AtanH4 = N3.frac (301684854950302452409333) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanH4_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 4 2 = q11EdgeS003G022082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH4 = N3.frac (301684854950302452409333) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b59fd5c2d1a615e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-668066609655917104369 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-60733328150537918579 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH5) = N3.frac (-60733328150537918579) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-60733328150537918579 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301684854950302452409333 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH5)) = N3.frac (301684854950302452409333) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301684854950302452409333 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301684854950302452409333 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH5)) = q11EdgeS003G022082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F04AtanDown ^ 2) 4 1 q11EdgeS003G022082F04AtanH5 q11EdgeS003G022082F04AtanH4 q11EdgeS003G022082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc81382b3a45dd2d : q11EdgeS003G022082F04AtanH3 = N3.frac (820683851951014591733797420442180995654367324285) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanH3_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 3 3 = q11EdgeS003G022082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH3 = N3.frac (820683851951014591733797420442180995654367324285) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc81382b3a45dd2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F04AtanH4 = N3.frac (301684854950302452409333) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b59fd5c2d1a615e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-668066609655917104369 : Int) * (301684854950302452409333 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-201545578231185679396471137246886128870675877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH4) = N3.frac (-201545578231185679396471137246886128870675877) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-201545578231185679396471137246886128870675877 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820683851951014591733797420442180995654367324285 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH4)) = N3.frac (820683851951014591733797420442180995654367324285) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820683851951014591733797420442180995654367324285 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820683851951014591733797420442180995654367324285 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH4)) = q11EdgeS003G022082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F04AtanDown ^ 2) 3 2 q11EdgeS003G022082F04AtanH4 q11EdgeS003G022082F04AtanH3 q11EdgeS003G022082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f128bef80adc246 : q11EdgeS003G022082F04AtanH2 = N3.frac (1736498721998360709792642357015763142689579791383776925464662566330916767) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanH2_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 2 4 = q11EdgeS003G022082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH2 = N3.frac (1736498721998360709792642357015763142689579791383776925464662566330916767) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f128bef80adc246
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F04AtanH3 = N3.frac (820683851951014591733797420442180995654367324285) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc81382b3a45dd2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-668066609655917104369 : Int) * (820683851951014591733797420442180995654367324285 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-548271478572272928183224055609454265619933920632097287258707613301165 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH3) = N3.frac (-548271478572272928183224055609454265619933920632097287258707613301165) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-548271478572272928183224055609454265619933920632097287258707613301165 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1736498721998360709792642357015763142689579791383776925464662566330916767 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH3)) = N3.frac (1736498721998360709792642357015763142689579791383776925464662566330916767) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1736498721998360709792642357015763142689579791383776925464662566330916767 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1736498721998360709792642357015763142689579791383776925464662566330916767 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH3)) = q11EdgeS003G022082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F04AtanDown ^ 2) 2 3 q11EdgeS003G022082F04AtanH3 q11EdgeS003G022082F04AtanH2 q11EdgeS003G022082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_feb37cd0299fbe75 : q11EdgeS003G022082F04AtanH1 = N3.frac (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanH1_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 1 5 = q11EdgeS003G022082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH1 = N3.frac (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_feb37cd0299fbe75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F04AtanH2 = N3.frac (1736498721998360709792642357015763142689579791383776925464662566330916767) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f128bef80adc246
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-668066609655917104369 : Int) * (1736498721998360709792642357015763142689579791383776925464662566330916767 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1160096813877277756423637550533257759518809183506391815601448926571352146732376421451791055023 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH2) = N3.frac (-1160096813877277756423637550533257759518809183506391815601448926571352146732376421451791055023) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1160096813877277756423637550533257759518809183506391815601448926571352146732376421451791055023 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH2)) = N3.frac (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH2)) = q11EdgeS003G022082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F04AtanDown ^ 2) 1 4 q11EdgeS003G022082F04AtanH2 q11EdgeS003G022082F04AtanH1 q11EdgeS003G022082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a20025c21bd5a6a2 : q11EdgeS003G022082F04AtanH0 = N3.frac (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanH0_exact : hsum (-q11EdgeS003G022082F04AtanDown ^ 2) 0 6 = q11EdgeS003G022082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge8 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (-668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F04AtanH0 = N3.frac (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a20025c21bd5a6a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F04AtanH1 = N3.frac (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_feb37cd0299fbe75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-668066609655917104369 : Int) * (874928335888058498225909484120572101745496717564339470857989835531760957255483474173903752415057 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-584510407048628705109499019278991223588977212564429667191347358159477607442291987661403257895581834160700678076084033 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH1) = N3.frac (-584510407048628705109499019278991223588977212564429667191347358159477607442291987661403257895581834160700678076084033) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-584510407048628705109499019278991223588977212564429667191347358159477607442291987661403257895581834160700678076084033 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH1)) = N3.frac (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F04AtanDown ^ 2)) * q11EdgeS003G022082F04AtanH1)) = q11EdgeS003G022082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F04AtanDown ^ 2) 0 5 q11EdgeS003G022082F04AtanH1 q11EdgeS003G022082F04AtanH0 q11EdgeS003G022082F04AtanH1_exact hBridge33
theorem q11EdgeS003G022082F04AtanP0_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6cd556edaba5f3ab : q11EdgeS003G022082F04AtanP1 = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanP1_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP1 = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cd556edaba5f3ab
  have hBridge2 : q11EdgeS003G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge10 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (668066609655917104369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04AtanP0 * (q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (668066609655917104369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (668066609655917104369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F04AtanP0 * (q11EdgeS003G022082F04AtanDown ^ 2)) = q11EdgeS003G022082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04AtanDown ^ 2) 0 q11EdgeS003G022082F04AtanP0 q11EdgeS003G022082F04AtanP1 q11EdgeS003G022082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cfe3e194ba3f1f4f : q11EdgeS003G022082F04AtanP2 = N3.frac (446312994937151512832021077245813638888161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanP2_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP2 = N3.frac (446312994937151512832021077245813638888161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cfe3e194ba3f1f4f
  have hBridge2 : q11EdgeS003G022082F04AtanP1 = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cd556edaba5f3ab
  have hBridge3 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge10 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (668066609655917104369 : Int) * (668066609655917104369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (446312994937151512832021077245813638888161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04AtanP1 * (q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (446312994937151512832021077245813638888161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446312994937151512832021077245813638888161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (446312994937151512832021077245813638888161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F04AtanP1 * (q11EdgeS003G022082F04AtanDown ^ 2)) = q11EdgeS003G022082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04AtanDown ^ 2) 1 q11EdgeS003G022082F04AtanP1 q11EdgeS003G022082F04AtanP2 q11EdgeS003G022082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a9dbc8a00c98f34e : q11EdgeS003G022082F04AtanP3 = N3.frac (298166809373041306578340885129944788867014405162978575755475409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanP3_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP3 = N3.frac (298166809373041306578340885129944788867014405162978575755475409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a9dbc8a00c98f34e
  have hBridge2 : q11EdgeS003G022082F04AtanP2 = N3.frac (446312994937151512832021077245813638888161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cfe3e194ba3f1f4f
  have hBridge3 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge10 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446312994937151512832021077245813638888161 : Int) * (668066609655917104369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (298166809373041306578340885129944788867014405162978575755475409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04AtanP2 * (q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (298166809373041306578340885129944788867014405162978575755475409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298166809373041306578340885129944788867014405162978575755475409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (298166809373041306578340885129944788867014405162978575755475409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F04AtanP2 * (q11EdgeS003G022082F04AtanDown ^ 2)) = q11EdgeS003G022082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04AtanDown ^ 2) 2 q11EdgeS003G022082F04AtanP2 q11EdgeS003G022082F04AtanP3 q11EdgeS003G022082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f53019cf7595e01f : q11EdgeS003G022082F04AtanP4 = N3.frac (199195289449769831925630450116714484082245101817876346297321940602233217868265961921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanP4_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP4 = N3.frac (199195289449769831925630450116714484082245101817876346297321940602233217868265961921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f53019cf7595e01f
  have hBridge2 : q11EdgeS003G022082F04AtanP3 = N3.frac (298166809373041306578340885129944788867014405162978575755475409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a9dbc8a00c98f34e
  have hBridge3 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge10 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298166809373041306578340885129944788867014405162978575755475409 : Int) * (668066609655917104369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (199195289449769831925630450116714484082245101817876346297321940602233217868265961921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04AtanP3 * (q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (199195289449769831925630450116714484082245101817876346297321940602233217868265961921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199195289449769831925630450116714484082245101817876346297321940602233217868265961921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (199195289449769831925630450116714484082245101817876346297321940602233217868265961921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F04AtanP3 * (q11EdgeS003G022082F04AtanDown ^ 2)) = q11EdgeS003G022082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04AtanDown ^ 2) 3 q11EdgeS003G022082F04AtanP3 q11EdgeS003G022082F04AtanP4 q11EdgeS003G022082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_657d9868f3256da7 : q11EdgeS003G022082F04AtanP5 = N3.frac (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanP5_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP5 = N3.frac (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_657d9868f3256da7
  have hBridge2 : q11EdgeS003G022082F04AtanP4 = N3.frac (199195289449769831925630450116714484082245101817876346297321940602233217868265961921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f53019cf7595e01f
  have hBridge3 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge10 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199195289449769831925630450116714484082245101817876346297321940602233217868265961921 : Int) * (668066609655917104369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04AtanP4 * (q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F04AtanP4 * (q11EdgeS003G022082F04AtanDown ^ 2)) = q11EdgeS003G022082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04AtanDown ^ 2) 4 q11EdgeS003G022082F04AtanP4 q11EdgeS003G022082F04AtanP5 q11EdgeS003G022082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a1d9dbcdc48a6c8 : q11EdgeS003G022082F04AtanP6 = N3.frac (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanP6_exact : (q11EdgeS003G022082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G022082F04AtanP6 = N3.frac (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a1d9dbcdc48a6c8
  have hBridge2 : q11EdgeS003G022082F04AtanP5 = N3.frac (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_657d9868f3256da7
  have hBridge3 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25846984537 : Int) * (25846984537 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (668066609655917104369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F04AtanDown ^ 2) = (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanDown) := pow_two q11EdgeS003G022082F04AtanDown
  have hBridge10 : (q11EdgeS003G022082F04AtanDown ^ 2) = N3.frac (668066609655917104369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133075721682136804904893718426808435797339424765476335881076605703670265707599274169663716527386736732849 : Int) * (668066609655917104369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F04AtanP5 * (q11EdgeS003G022082F04AtanDown ^ 2)) = N3.frac (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F04AtanP5 * (q11EdgeS003G022082F04AtanDown ^ 2)) = q11EdgeS003G022082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F04AtanDown ^ 2) 5 q11EdgeS003G022082F04AtanP5 q11EdgeS003G022082F04AtanP6 q11EdgeS003G022082F04AtanP5_exact hBridge19
def q11EdgeS003G022082F04AtanSeries : QI := ⟨((80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Rat) / (4095 * 2 ^ 507)), ((80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS003G022082F04AtanShifted : QI := ⟨((80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Rat) / (4095 * 2 ^ 507)), ((80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS003G022082F04AtanPositive : QI := ⟨((49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361 : Rat) / (78105926513671875 * 2 ^ 507)), ((49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS003G022082F04AtanValue : QI := ⟨((1675452895593 : Rat) / 1099511627776), ((1675452895595 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f39ced44fd35f7ae : q11EdgeS003G022082F04AtanSeries.lo = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02c5aaf5d9351cdd : q11EdgeS003G022082F04AtanSeries.hi = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanSeries_exact : atser q11EdgeS003G022082F04AtanRatio = q11EdgeS003G022082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082F04AtanRatio q11EdgeS003G022082F04AtanDown q11EdgeS003G022082F04AtanUp q11EdgeS003G022082F04AtanH0 q11EdgeS003G022082F04AtanP6 q11EdgeS003G022082F04AtanSeries
    q11EdgeS003G022082F04AtanDown_exact q11EdgeS003G022082F04AtanUp_exact q11EdgeS003G022082F04AtanH0_exact q11EdgeS003G022082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04AtanDown = N3.frac (25846984537) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082F04AtanUp = N3.frac (51693969075) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F04AtanH0 = N3.frac (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a20025c21bd5a6a2
  have hBridge7 : q11EdgeS003G022082F04AtanP6 = N3.frac (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a1d9dbcdc48a6c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25846984537 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25846984537 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (25846984537 : Int) * (793759934512264072214435949399616263086818566480018975158646247671434273305941473938450204440584317484500919606509326527 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (20516300753428622111387177332308795985738723376333556970392116685416633918750501147114110923920271589266594006231726687289652912999 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanH0) = N3.frac (20516300753428622111387177332308795985738723376333556970392116685416633918750501147114110923920271589266594006231726687289652912999) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25846984537 : Int) * (88903446211699553154469036880538090623932167995535515188231240391788876820823382983881884522760474607816526783467443603717281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) = N3.frac (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) / (13 : Rat)) = N3.frac (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((20516300753428622111387177332308795985738723376333556970392116685416633918750501147114110923920271589266594006231726687289652912999 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanH0) - ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) / (13 : Rat))) = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((20516300753428622111387177332308795985738723376333556970392116685416633918750501147114110923920271589266594006231726687289652912999 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2297885999519809578873370768696550744596279428317492746104541514786896920956419699592423989494209611743014907105329362068200117726683897 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (80608728537346526617333886092741922175750010112872290763640072730607309901565439156956506361152123924000670422604592750413868261794864825128150380932368483 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanH0) + ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) / (13 : Rat))) = N3.frac (80608728537346526617333886092741922175750010112872290763640072730607309901565439156956506361152123924000670422604592750413868261794864825128150380932368483) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51693969075 : Int) * 549755813888 - (25846984537 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G022082F04AtanUp - q11EdgeS003G022082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((80608728537346526617333886092741922175750010112872290763640072730607309901565439156956506361152123924000670422604592750413868261794864825128150380932368483 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanH0) + ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F04AtanUp - q11EdgeS003G022082F04AtanDown)) = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082F04AtanSeries.lo = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f39ced44fd35f7ae
  have hBridge52 : q11EdgeS003G022082F04AtanSeries.hi = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02c5aaf5d9351cdd
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanH0) - ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) / (13 : Rat))) = q11EdgeS003G022082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanH0) + ((q11EdgeS003G022082F04AtanDown * q11EdgeS003G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F04AtanUp - q11EdgeS003G022082F04AtanDown)) = q11EdgeS003G022082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0127b9d5a4955572 : q11EdgeS003G022082F04AtanShifted.lo = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c344b9badb5c0ed : q11EdgeS003G022082F04AtanShifted.hi = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanShifted_exact : atanS q11EdgeS003G022082F04AtanReduced = q11EdgeS003G022082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082F04AtanReduced q11EdgeS003G022082F04AtanRatio q11EdgeS003G022082F04AtanIndex q11EdgeS003G022082F04AtanSeries q11EdgeS003G022082F04AtanShifted
    q11EdgeS003G022082F04AtanIndex_exact q11EdgeS003G022082F04AtanRatio_exact q11EdgeS003G022082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04AtanSeries.lo = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f39ced44fd35f7ae
  have hBridge5 : q11EdgeS003G022082F04AtanSeries.hi = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02c5aaf5d9351cdd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G022082F04AtanSeries.lo) = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G022082F04AtanSeries.hi) = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G022082F04AtanShifted.lo = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0127b9d5a4955572
  have hBridge17 : q11EdgeS003G022082F04AtanShifted.hi = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c344b9badb5c0ed
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G022082F04AtanSeries.lo) = q11EdgeS003G022082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G022082F04AtanSeries.hi) = q11EdgeS003G022082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G022082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5a5285db238e275f : q11EdgeS003G022082F04AtanPositive.lo = N3.frac (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b4e21fa7d57ac1e : q11EdgeS003G022082F04AtanPositive.hi = N3.frac (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F04AtanPositive_exact : atanP q11EdgeS003G022082F04AtanMagnitude = q11EdgeS003G022082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082F04AtanMagnitude q11EdgeS003G022082F04AtanReduced q11EdgeS003G022082F04AtanShifted q11EdgeS003G022082F04AtanPositive
    q11EdgeS003G022082F04AtanReduced_exact q11EdgeS003G022082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04AtanMagnitude = N3.frac (34980709910820266688229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (34980709910820266688229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33336078157370266688228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082F04AtanShifted.lo = N3.frac (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0127b9d5a4955572
  have hBridge24 : q11EdgeS003G022082F04AtanShifted.hi = N3.frac (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c344b9badb5c0ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (80608728538907019819670798713287288466766003279625282633050846273425699519444577007355302774041852133478819790512245494913643667160692395978575860464748643 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F04AtanShifted.hi) = N3.frac (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (80608728537346525169665706395261887485526425834045321667984032890586879855704284841211446158607713180773557041252537352314476785437366722162076213121513373 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F04AtanShifted.lo) = N3.frac (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082F04AtanPositive.lo = N3.frac (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a5285db238e275f
  have hBridge46 : q11EdgeS003G022082F04AtanPositive.hi = N3.frac (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b4e21fa7d57ac1e
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F04AtanShifted.hi) = q11EdgeS003G022082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F04AtanShifted.lo) = q11EdgeS003G022082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082F04AtanValue_exact : atanI q11EdgeS003G022082F04AtanArgument = q11EdgeS003G022082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082F04AtanArgument q11EdgeS003G022082F04AtanMagnitude q11EdgeS003G022082F04AtanPositive q11EdgeS003G022082F04AtanValue
    q11EdgeS003G022082F04AtanMagnitude_exact q11EdgeS003G022082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04AtanArgument = N3.frac (34980709910820266688229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (34980709910820266688229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34980709910820266688229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F04AtanPositive.lo = N3.frac (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a5285db238e275f
  have hBridge10 : q11EdgeS003G022082F04AtanPositive.hi = N3.frac (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b4e21fa7d57ac1e
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1675452895593 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13632486059164502025849212475757343141798617317162394926045983221801136490484894331493872180101048553299257702797697851380652121436673663263471401288711431109205752283136 rfl
  have hInt13 : (49868256653007956162104209653371550563006397534729329690296523474144098563874899722460152509067527487381465772423514037394165239246870328322893478510622359935865744256361 : Int) * 1099511627776 < ((1675452895593 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19093428343508107734170347603610377874625086732023030642640731017343560521910472617351320759534150478763439981534232057756908097204441289259429771754488568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS003G022082F04AtanPositive.lo) = N3.frac (1675452895593) 1099511627776 := root129_rdn_cert (1675452895593 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1675452895595 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13632516598879302991848728992720701459229129684292307897986980506589349784553455020843802783931364435046915501992029914589381065188650456488749358795851564562749170122751 rfl
  have hInt17 : (49868256653037720235639823560674399561918639375149589792057315040174762700075196166087513884285947707301497072152430925777271675089095119047027088917473016600030543090327 : Int) * 1099511627776 ≤ (1675452895595 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19093397803793306768170831086647019557194574364893117670699733732555347227841911928001390155703834597015782182339899994548179153452464496034151814247348435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS003G022082F04AtanPositive.hi) = N3.frac (1675452895595) 1099511627776 := root129_rup_cert (1675452895595 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082F04AtanValue.lo = N3.frac (1675452895593) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082F04AtanValue.hi = N3.frac (1675452895595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675452895593 : Int) * 1099511627776 = (1675452895593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082F04AtanPositive.lo) = q11EdgeS003G022082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675452895595 : Int) * 1099511627776 = (1675452895595 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082F04AtanPositive.hi) = q11EdgeS003G022082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082F04 : EV := ⟨⟨((939923937765 : Rat) / 137438953472), ((1879847875623 : Rat) / 274877906944)⟩, ⟨((4235410068445 : Rat) / 2199023255552), ((4235410068553 : Rat) / 2199023255552)⟩, ⟨((1675452895593 : Rat) / 1099511627776), ((1675452895595 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082F04AtU_exact : edge q11EdgeS003G022082F04U q11EdgeS003G022082Y = q11EdgeS003G022082F04 := by
  refine q11Edge082_exact q11EdgeS003G022082F04U q11EdgeS003G022082Y q11EdgeS003G022082F04LogArgument q11EdgeS003G022082F04AtanArgument q11EdgeS003G022082F04LogValue q11EdgeS003G022082F04AtanValue q11EdgeS003G022082F04
    q11EdgeS003G022082F04LogArgument_exact q11EdgeS003G022082F04AtanArgument_exact q11EdgeS003G022082F04LogValue_exact q11EdgeS003G022082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F04U = N3.frac (34980709910820266688229) (5103156446461967605000) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (5103156446461967605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103156446461967604999 rfl
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (34980709910820266688229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34980709910820266688229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082F04LogValue.lo = N3.frac (4235410068445) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082F04LogValue.hi = N3.frac (4235410068553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4235410068445 : Int) * (2199023255552 : Int) = (4235410068445 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) = N3.frac (4235410068445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4235410068553 : Int) * (2199023255552 : Int) = (4235410068553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) = N3.frac (4235410068553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082F04AtanValue.lo = N3.frac (1675452895593) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082F04AtanValue.hi = N3.frac (1675452895595) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4235410068445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2036386812893 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) - (1 : Rat)) = N3.frac (2036386812893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34980709910820266688229 : Int) * (2036386812893 : Int) * (11221959702489971594898660392960000 : Int) = (71234256368029861136594949388536497 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) - (1 : Rat))) = N3.frac (71234256368029861136594949388536497) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1675452895593 : Int) * (8767156017570290308514578432 : Int) = (4305473489846867761790390625 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.lo) = N3.frac (4305473489846867761790390625) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((71234256368029861136594949388536497 : Int) * 8767156017570290308514578432 + (4305473489846867761790390625 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (76745262435033851871686649388536497 : Int) * 11221959702489971594898660392960000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.lo)) = N3.frac (76745262435033851871686649388536497) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4235410068553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2036386813001 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) - (1 : Rat)) = N3.frac (2036386813001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34980709910820266688229 : Int) * (2036386813001 : Int) * (11221959702489971594898660392960000 : Int) = (71234256371807777806963538190865229 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) - (1 : Rat))) = N3.frac (71234256371807777806963538190865229) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1675452895595 : Int) * (8767156017570290308514578432 : Int) = (4305473489852007236019921875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.hi) = N3.frac (4305473489852007236019921875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71234256371807777806963538190865229 : Int) * 8767156017570290308514578432 + (4305473489852007236019921875 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (76745262438818347069069038190865229 : Int) * 11221959702489971594898660392960000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.hi)) = N3.frac (76745262438818347069069038190865229) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7519391502120 : Int) * 11221959702489971594898660392960000 ≤ (76745262435033851871686649388536497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4200105900282054401915017779740672 rfl
  have hInt80 : (76745262435033851871686649388536497 : Int) * 1099511627776 < ((7519391502120 : Int)+1) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7021853802207917192983642613219327 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.lo))) = N3.frac (7519391502120) 1099511627776 := root129_rdn_cert (7519391502120 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7519391502492 : Int)-1) * 11221959702489971594898660392960000 < (76745262438818347069069038190865229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949531060867319058291232765640703 rfl
  have hInt84 : (76745262438818347069069038190865229 : Int) * 1099511627776 ≤ (7519391502492 : Int) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9272428641622652536607427627319296 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.hi))) = N3.frac (7519391502492) 1099511627776 := root129_rup_cert (7519391502492 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082F04.g.lo = N3.frac (939923937765) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7519391502120 : Int) * 137438953472 = (939923937765 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.lo))) = q11EdgeS003G022082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082F04.g.hi = N3.frac (1879847875623) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7519391502492 : Int) * 274877906944 = (1879847875623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F04AtanValue.hi))) = q11EdgeS003G022082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082F04.l.lo = N3.frac (4235410068445) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4235410068445 : Int) * 2199023255552 = (4235410068445 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.lo) = q11EdgeS003G022082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082F04.l.hi = N3.frac (4235410068553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4235410068553 : Int) * 2199023255552 = (4235410068553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F04LogValue.hi) = q11EdgeS003G022082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082F04.a.lo = N3.frac (1675452895593) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1675452895593 : Int) * 1099511627776 = (1675452895593 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082F04AtanValue.lo = q11EdgeS003G022082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082F04.a.hi = N3.frac (1675452895595) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1675452895595 : Int) * 1099511627776 = (1675452895595 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082F04AtanValue.hi = q11EdgeS003G022082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082F04_exact : edge (q11EdgeS003G022082X + frequencyEdge 4) q11EdgeS003G022082Y = q11EdgeS003G022082F04 := by
  rw [q11EdgeS003G022082F04U_exact]
  exact q11EdgeS003G022082F04AtU_exact

end Li2Lean.P0.Q11Data
end
