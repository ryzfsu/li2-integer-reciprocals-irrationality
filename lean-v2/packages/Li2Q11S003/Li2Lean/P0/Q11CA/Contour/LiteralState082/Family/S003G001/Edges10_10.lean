/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082F01U : Rat := ((19590951015158668989661 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082F01LogArgument : Rat := ((384950512880723042703744060760110042524894921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082F01AtanArgument : Rat := ((19590951015158668989661 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082F01U_exact : q11EdgeS003G001082X + frequencyEdge 1 = q11EdgeS003G001082F01U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 2 + (3 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (19590951015158668989661 : Int) * 5043673888841805445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G001082X + frequencyEdge 1) = N3.frac (19590951015158668989661) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082F01U = N3.frac (19590951015158668989661) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19590951015158668989661 : Int) * 5043673888841805445000 = (19590951015158668989661 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X + frequencyEdge 1) = q11EdgeS003G001082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082F01LogArgument_exact : q11EdgeS003G001082F01U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082F01LogArgument := by
  have hBridge1 : q11EdgeS003G001082F01U = N3.frac (19590951015158668989661) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19590951015158668989661 : Int) * (19590951015158668989661 : Int) * (25438646296984620828154076727231648025000000 : Int) = (383805361678346483033121560760110042524894921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082F01U * q11EdgeS003G001082F01U) = N3.frac (383805361678346483033121560760110042524894921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01U ^ 2) = (q11EdgeS003G001082F01U * q11EdgeS003G001082F01U) := pow_two q11EdgeS003G001082F01U
  have hBridge8 : (q11EdgeS003G001082F01U ^ 2) = N3.frac (383805361678346483033121560760110042524894921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383805361678346483033121560760110042524894921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (384950512880723042703744060760110042524894921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082F01U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (384950512880723042703744060760110042524894921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082F01LogArgument = N3.frac (384950512880723042703744060760110042524894921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384950512880723042703744060760110042524894921 : Int) * 25438646296984620828154076727231648025000000 = (384950512880723042703744060760110042524894921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082F01U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082F01AtanArgument_exact : q11EdgeS003G001082F01U / q11EdgeS003G001082Y = q11EdgeS003G001082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G001082F01U = N3.frac (19590951015158668989661) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19590951015158668989661 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (19590951015158668989661 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082F01U / q11EdgeS003G001082Y) = N3.frac (19590951015158668989661) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082F01AtanArgument = N3.frac (19590951015158668989661) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19590951015158668989661 : Int) * 1070117377850000000000 = (19590951015158668989661 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082F01U / q11EdgeS003G001082Y) = q11EdgeS003G001082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082F01LogK : Int := 4
def q11EdgeS003G001082F01LogDown : Rat := ((519949008009 : Rat) / 549755813888)
def q11EdgeS003G001082F01LogUp : Rat := ((1039898016019 : Rat) / 1099511627776)
def q11EdgeS003G001082F01LogY : Rat := ((-29806805879 : Rat) / 1069704821897)
theorem q11EdgeS003G001082F01LogK_exact : logRed q11EdgeS003G001082F01LogArgument = q11EdgeS003G001082F01LogK := by
  have hBridge1 : q11EdgeS003G001082F01LogArgument = N3.frac (384950512880723042703744060760110042524894921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2184469951494523418019434011206531255183481 : Int) * 384950512880723042703744060760110042524894921 + (-33056508525770999246932611804078207749387764 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082F01LogArgument.num = (384950512880723042703744060760110042524894921 : Int) ∧ q11EdgeS003G001082F01LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (2184469951494523418019434011206531255183481) (-33056508525770999246932611804078207749387764) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384950512880723042703744060760110042524894921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384950512880723042703744060760110042524894921 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384950512880723042703744060760110042524894921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407018340751753933250465227635706368400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384950512880723042703744060760110042524894921 : Int) * 1 * (407018340751753933250465227635706368400000000 : Int) = (384950512880723042703744060760110042524894921 : Int) * 25438646296984620828154076727231648025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082F01LogArgument / pow2z (4 : Int)) = N3.frac (384950512880723042703744060760110042524894921) (407018340751753933250465227635706368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (407018340751753933250465227635706368400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407018340751753933250465227635706368399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384950512880723042703744060760110042524894921 : Int) * 3 ≤ (4 : Int) * 407018340751753933250465227635706368400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473221824364846604890628728262495346025315237 rfl
  have hBridge42 : (q11EdgeS003G001082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (407018340751753933250465227635706368400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407018340751753933250465227635706368399999999 rfl
  have hInt45 : (2 : Int) * 407018340751753933250465227635706368400000000 ≤ (384950512880723042703744060760110042524894921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340814857138661261610301727008917390774684763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G001082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384950512880723042703744060760110042524894921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G001082F01LogDown_exact : rdn (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK) = q11EdgeS003G001082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogArgument = N3.frac (384950512880723042703744060760110042524894921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407018340751753933250465227635706368400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384950512880723042703744060760110042524894921 : Int) * 1 * (407018340751753933250465227635706368400000000 : Int) = (384950512880723042703744060760110042524894921 : Int) * 25438646296984620828154076727231648025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK) = N3.frac (384950512880723042703744060760110042524894921) (407018340751753933250465227635706368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407018340751753933250465227635706368400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039898016018 : Int) * 407018340751753933250465227635706368400000000 ≤ (384950512880723042703744060760110042524894921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653774138400282173043350263986560864925696 rfl
  have hInt18 : (384950512880723042703744060760110042524894921 : Int) * 1099511627776 < ((1039898016018 : Int)+1) * 407018340751753933250465227635706368400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404364566613353651077421877371719807535074303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK)) = N3.frac (1039898016018) 1099511627776 := root129_rdn_cert (1039898016018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F01LogDown = N3.frac (519949008009) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039898016018 : Int) * 549755813888 = (519949008009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK)) = q11EdgeS003G001082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F01LogUp_exact : rup (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK) = q11EdgeS003G001082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G001082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogArgument = N3.frac (384950512880723042703744060760110042524894921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407018340751753933250465227635706368400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384950512880723042703744060760110042524894921 : Int) * 1 * (407018340751753933250465227635706368400000000 : Int) = (384950512880723042703744060760110042524894921 : Int) * 25438646296984620828154076727231648025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK) = N3.frac (384950512880723042703744060760110042524894921) (407018340751753933250465227635706368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407018340751753933250465227635706368400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039898016019 : Int)-1) * 407018340751753933250465227635706368400000000 < (384950512880723042703744060760110042524894921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2653774138400282173043350263986560864925695 rfl
  have hInt18 : (384950512880723042703744060760110042524894921 : Int) * 1099511627776 ≤ (1039898016019 : Int) * 407018340751753933250465227635706368400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404364566613353651077421877371719807535074304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK)) = N3.frac (1039898016019) 1099511627776 := root129_rup_cert (1039898016019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F01LogUp = N3.frac (1039898016019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039898016019 : Int) * 1099511627776 = (1039898016019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082F01LogArgument / pow2z q11EdgeS003G001082F01LogK)) = q11EdgeS003G001082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F01LogY_exact : logCoordinate q11EdgeS003G001082F01LogDown = q11EdgeS003G001082F01LogY := by
  have hBridge1 : q11EdgeS003G001082F01LogDown = N3.frac (519949008009) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((519949008009 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-29806805879 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082F01LogDown - (1 : Rat)) = N3.frac (-29806805879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((519949008009 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1069704821897 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082F01LogDown + (1 : Rat)) = N3.frac (1069704821897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29806805879 : Int) * 549755813888 * (1069704821897 : Int) = (-29806805879 : Int) * 549755813888 * (1069704821897 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082F01LogDown - (1 : Rat)) / (q11EdgeS003G001082F01LogDown + (1 : Rat))) = N3.frac (-29806805879) (1069704821897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082F01LogDown = ((q11EdgeS003G001082F01LogDown - (1 : Rat)) / (q11EdgeS003G001082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082F01LogDown = N3.frac (-29806805879) (1069704821897) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt23 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29806805879 : Int) * 1069704821897 = (-29806805879 : Int) * 1069704821897 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082F01LogDown = q11EdgeS003G001082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082F01LogH0 : Rat := ((6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572 : Rat) / 6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785)
def q11EdgeS003G001082F01LogH1 : Rat := ((1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307 : Rat) / 5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865)
def q11EdgeS003G001082F01LogH2 : Rat := ((1038862072744903067168850052341287223023528351716290030953531038029624914272 : Rat) / 5191429489822033426825888169575783652040031350768079011761071812863618132985)
def q11EdgeS003G001082F01LogH3 : Rat := ((129703997802332126247974543063393770196437781261135 : Rat) / 907379678167710862984302372926622563710857811192533)
def q11EdgeS003G001082F01LogH4 : Rat := ((12594948476976992898128468 : Rat) / 113282572192979556577182291)
def q11EdgeS003G001082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F01LogP1 : Rat := ((888445676708388962641 : Rat) / 1144268405989692490678609)
def q11EdgeS003G001082F01LogP2 : Rat := ((789335720461827198070858903023592093694881 : Rat) / 1309350184946191721478069802202918562353330174881)
def q11EdgeS003G001082F01LogP3 : Rat := ((701281908315811809378690260278229096355765509386602028361940721 : Rat) / 1498248049010687857669808995548566710545463593295260898055143380335820529)
def q11EdgeS003G001082F01LogP4 : Rat := ((623050879596991808022972407351054825804412222088467547104817555635994043834725604161 : Rat) / 1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161)
def q11EdgeS003G001082F01LogP5 : Rat := ((553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201 : Rat) / 1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049)
def q11EdgeS003G001082F01LogP6 : Rat := ((491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841 : Rat) / 2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841)
theorem q11EdgeS003G001082F01LogH6_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 6 0 = q11EdgeS003G001082F01LogH6 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082F01LogH5_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 5 1 = q11EdgeS003G001082F01LogH5 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888445676708388962641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1144268405989692490678609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH6)) = q11EdgeS003G001082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 5 0 q11EdgeS003G001082F01LogH6 q11EdgeS003G001082F01LogH5 q11EdgeS003G001082F01LogH6_exact hBridge32
theorem q11EdgeS003G001082F01LogH4_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 4 2 = q11EdgeS003G001082F01LogH4 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH4 = N3.frac (12594948476976992898128468) (113282572192979556577182291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12586952465886617397464699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888445676708388962641 : Int) * (1 : Int) * (12586952465886617397464699 : Int) = (888445676708388962641 : Int) * 1144268405989692490678609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH5) = N3.frac (888445676708388962641) (12586952465886617397464699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12586952465886617397464699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113282572192979556577182291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12586952465886617397464699 + (888445676708388962641 : Int) * 9) * (113282572192979556577182291 : Int) = (12594948476976992898128468 : Int) * 9 * 12586952465886617397464699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH5)) = N3.frac (12594948476976992898128468) (113282572192979556577182291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113282572192979556577182291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113282572192979556577182291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12594948476976992898128468 : Int) * 113282572192979556577182291 = (12594948476976992898128468 : Int) * 113282572192979556577182291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH5)) = q11EdgeS003G001082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 4 1 q11EdgeS003G001082F01LogH5 q11EdgeS003G001082F01LogH4 q11EdgeS003G001082F01LogH5_exact hBridge32
theorem q11EdgeS003G001082F01LogH3_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 3 3 = q11EdgeS003G001082F01LogH3 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH3 = N3.frac (129703997802332126247974543063393770196437781261135) (907379678167710862984302372926622563710857811192533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F01LogH4 = N3.frac (12594948476976992898128468) (113282572192979556577182291) := rfl
  have hInt19 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113282572192979556577182291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129625668309672980426328910418088937672979687313219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888445676708388962641 : Int) * (12594948476976992898128468 : Int) * (129625668309672980426328910418088937672979687313219 : Int) = (11189927522735117377947520757833217636870563988 : Int) * 1144268405989692490678609 * 113282572192979556577182291 := rfl
  have hBridge23 : ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH4) = N3.frac (11189927522735117377947520757833217636870563988) (129625668309672980426328910418088937672979687313219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129625668309672980426328910418088937672979687313219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907379678167710862984302372926622563710857811192533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129625668309672980426328910418088937672979687313219 + (11189927522735117377947520757833217636870563988 : Int) * 7) * (907379678167710862984302372926622563710857811192533 : Int) = (129703997802332126247974543063393770196437781261135 : Int) * 7 * 129625668309672980426328910418088937672979687313219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH4)) = N3.frac (129703997802332126247974543063393770196437781261135) (907379678167710862984302372926622563710857811192533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907379678167710862984302372926622563710857811192533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907379678167710862984302372926622563710857811192533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129703997802332126247974543063393770196437781261135 : Int) * 907379678167710862984302372926622563710857811192533 = (129703997802332126247974543063393770196437781261135 : Int) * 907379678167710862984302372926622563710857811192533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH4)) = q11EdgeS003G001082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 3 2 q11EdgeS003G001082F01LogH4 q11EdgeS003G001082F01LogH3 q11EdgeS003G001082F01LogH4_exact hBridge32
theorem q11EdgeS003G001082F01LogH2_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 2 4 = q11EdgeS003G001082F01LogH2 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH2 = N3.frac (1038862072744903067168850052341287223023528351716290030953531038029624914272) (5191429489822033426825888169575783652040031350768079011761071812863618132985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F01LogH3 = N3.frac (129703997802332126247974543063393770196437781261135) (907379678167710862984302372926622563710857811192533) := rfl
  have hInt19 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907379678167710862984302372926622563710857811192533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1038285897964406685365177633915156730408006270153615802352214362572723626597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888445676708388962641 : Int) * (129703997802332126247974543063393770196437781261135 : Int) * (1038285897964406685365177633915156730408006270153615802352214362572723626597 : Int) = (115234956099276360734483685226098523104416312534845720263335091380257535 : Int) * 1144268405989692490678609 * 907379678167710862984302372926622563710857811192533 := rfl
  have hBridge23 : ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH3) = N3.frac (115234956099276360734483685226098523104416312534845720263335091380257535) (1038285897964406685365177633915156730408006270153615802352214362572723626597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1038285897964406685365177633915156730408006270153615802352214362572723626597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5191429489822033426825888169575783652040031350768079011761071812863618132985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1038285897964406685365177633915156730408006270153615802352214362572723626597 + (115234956099276360734483685226098523104416312534845720263335091380257535 : Int) * 5) * (5191429489822033426825888169575783652040031350768079011761071812863618132985 : Int) = (1038862072744903067168850052341287223023528351716290030953531038029624914272 : Int) * 5 * 1038285897964406685365177633915156730408006270153615802352214362572723626597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH3)) = N3.frac (1038862072744903067168850052341287223023528351716290030953531038029624914272) (5191429489822033426825888169575783652040031350768079011761071812863618132985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5191429489822033426825888169575783652040031350768079011761071812863618132985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5191429489822033426825888169575783652040031350768079011761071812863618132985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1038862072744903067168850052341287223023528351716290030953531038029624914272 : Int) * 5191429489822033426825888169575783652040031350768079011761071812863618132985 = (1038862072744903067168850052341287223023528351716290030953531038029624914272 : Int) * 5191429489822033426825888169575783652040031350768079011761071812863618132985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH3)) = q11EdgeS003G001082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 2 3 q11EdgeS003G001082F01LogH3 q11EdgeS003G001082F01LogH2 q11EdgeS003G001082F01LogH3_exact hBridge32
theorem q11EdgeS003G001082F01LogH1_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 1 5 = q11EdgeS003G001082F01LogH1 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH1 = N3.frac (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307) (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F01LogH2 = N3.frac (1038862072744903067168850052341287223023528351716290030953531038029624914272) (5191429489822033426825888169575783652040031350768079011761071812863618132985) := rfl
  have hInt19 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5191429489822033426825888169575783652040031350768079011761071812863618132985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888445676708388962641 : Int) * (1038862072744903067168850052341287223023528351716290030953531038029624914272 : Int) * (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) = (922972517226525007104143354066831142936224419558009917370526094637473447092631001519470635712352 : Int) * 1144268405989692490678609 * 5191429489822033426825888169575783652040031350768079011761071812863618132985 := rfl
  have hBridge23 : ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH2) = N3.frac (922972517226525007104143354066831142936224419558009917370526094637473447092631001519470635712352) (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 + (922972517226525007104143354066831142936224419558009917370526094637473447092631001519470635712352 : Int) * 3) * (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) = (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307 : Int) * 3 * 5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH2)) = N3.frac (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307) (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307 : Int) * 5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 = (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307 : Int) * 5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH2)) = q11EdgeS003G001082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 1 4 q11EdgeS003G001082F01LogH2 q11EdgeS003G001082F01LogH1 q11EdgeS003G001082F01LogH2_exact hBridge32
theorem q11EdgeS003G001082F01LogH0_exact : hsum (q11EdgeS003G001082F01LogY ^ 2) 0 6 = q11EdgeS003G001082F01LogH0 := by
  have hBridge1 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt2 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge6 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge8 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F01LogH0 = N3.frac (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572) (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F01LogH1 = N3.frac (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307) (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865) := rfl
  have hInt19 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888445676708388962641 : Int) * (1981052554892740093385468130762746106775873018102834833666962209086584333845026391409400410721318307 : Int) * (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) = (1760057577726563344057926225787325595346045738725955439694600780401082902382549371956005612925752081760464542039692368787 : Int) * 1144268405989692490678609 * 5940388747126540705135091962226037826898810381049830471248775048975840581193801281223642820256817865 := rfl
  have hBridge23 : ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH1) = N3.frac (1760057577726563344057926225787325595346045738725955439694600780401082902382549371956005612925752081760464542039692368787) (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 + (1760057577726563344057926225787325595346045738725955439694600780401082902382549371956005612925752081760464542039692368787 : Int) * 1) * (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) = (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572 : Int) * 1 * 6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH1)) = N3.frac (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572) (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572 : Int) * 6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 = (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572 : Int) * 6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F01LogY ^ 2) * q11EdgeS003G001082F01LogH1)) = q11EdgeS003G001082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 0 5 q11EdgeS003G001082F01LogH1 q11EdgeS003G001082F01LogH0 q11EdgeS003G001082F01LogH1_exact hBridge32
theorem q11EdgeS003G001082F01LogP0_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F01LogP0 := by
  have hBridge1 : q11EdgeS003G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082F01LogP1_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F01LogP1 := by
  have hBridge1 : q11EdgeS003G001082F01LogP1 = N3.frac (888445676708388962641) (1144268405989692490678609) := rfl
  have hBridge2 : q11EdgeS003G001082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt4 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge8 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge10 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (888445676708388962641 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1 * 1144268405989692490678609 := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogP0 * (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (888445676708388962641 : Int) * 1144268405989692490678609 = (888445676708388962641 : Int) * 1144268405989692490678609 := rfl
  have hBridge19 : (q11EdgeS003G001082F01LogP0 * (q11EdgeS003G001082F01LogY ^ 2)) = q11EdgeS003G001082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 0 q11EdgeS003G001082F01LogP0 q11EdgeS003G001082F01LogP1 q11EdgeS003G001082F01LogP0_exact hBridge19
theorem q11EdgeS003G001082F01LogP2_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F01LogP2 := by
  have hBridge1 : q11EdgeS003G001082F01LogP2 = N3.frac (789335720461827198070858903023592093694881) (1309350184946191721478069802202918562353330174881) := rfl
  have hBridge2 : q11EdgeS003G001082F01LogP1 = N3.frac (888445676708388962641) (1144268405989692490678609) := rfl
  have hBridge3 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt4 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge8 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge10 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge9.trans hBridge8
  have hInt11 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1309350184946191721478069802202918562353330174881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (888445676708388962641 : Int) * (888445676708388962641 : Int) * (1309350184946191721478069802202918562353330174881 : Int) = (789335720461827198070858903023592093694881 : Int) * 1144268405989692490678609 * 1144268405989692490678609 := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogP1 * (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (789335720461827198070858903023592093694881) (1309350184946191721478069802202918562353330174881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1309350184946191721478069802202918562353330174881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1309350184946191721478069802202918562353330174881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (789335720461827198070858903023592093694881 : Int) * 1309350184946191721478069802202918562353330174881 = (789335720461827198070858903023592093694881 : Int) * 1309350184946191721478069802202918562353330174881 := rfl
  have hBridge19 : (q11EdgeS003G001082F01LogP1 * (q11EdgeS003G001082F01LogY ^ 2)) = q11EdgeS003G001082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 1 q11EdgeS003G001082F01LogP1 q11EdgeS003G001082F01LogP2 q11EdgeS003G001082F01LogP1_exact hBridge19
theorem q11EdgeS003G001082F01LogP3_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F01LogP3 := by
  have hBridge1 : q11EdgeS003G001082F01LogP3 = N3.frac (701281908315811809378690260278229096355765509386602028361940721) (1498248049010687857669808995548566710545463593295260898055143380335820529) := rfl
  have hBridge2 : q11EdgeS003G001082F01LogP2 = N3.frac (789335720461827198070858903023592093694881) (1309350184946191721478069802202918562353330174881) := rfl
  have hBridge3 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt4 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge8 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge10 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge9.trans hBridge8
  have hInt11 : (1309350184946191721478069802202918562353330174881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1498248049010687857669808995548566710545463593295260898055143380335820529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (789335720461827198070858903023592093694881 : Int) * (888445676708388962641 : Int) * (1498248049010687857669808995548566710545463593295260898055143380335820529 : Int) = (701281908315811809378690260278229096355765509386602028361940721 : Int) * 1309350184946191721478069802202918562353330174881 * 1144268405989692490678609 := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogP2 * (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (701281908315811809378690260278229096355765509386602028361940721) (1498248049010687857669808995548566710545463593295260898055143380335820529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1498248049010687857669808995548566710545463593295260898055143380335820529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1498248049010687857669808995548566710545463593295260898055143380335820529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (701281908315811809378690260278229096355765509386602028361940721 : Int) * 1498248049010687857669808995548566710545463593295260898055143380335820529 = (701281908315811809378690260278229096355765509386602028361940721 : Int) * 1498248049010687857669808995548566710545463593295260898055143380335820529 := rfl
  have hBridge19 : (q11EdgeS003G001082F01LogP2 * (q11EdgeS003G001082F01LogY ^ 2)) = q11EdgeS003G001082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 2 q11EdgeS003G001082F01LogP2 q11EdgeS003G001082F01LogP3 q11EdgeS003G001082F01LogP2_exact hBridge19
theorem q11EdgeS003G001082F01LogP4_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F01LogP4 := by
  have hBridge1 : q11EdgeS003G001082F01LogP4 = N3.frac (623050879596991808022972407351054825804412222088467547104817555635994043834725604161) (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161) := rfl
  have hBridge2 : q11EdgeS003G001082F01LogP3 = N3.frac (701281908315811809378690260278229096355765509386602028361940721) (1498248049010687857669808995548566710545463593295260898055143380335820529) := rfl
  have hBridge3 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt4 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge8 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge10 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge9.trans hBridge8
  have hInt11 : (1498248049010687857669808995548566710545463593295260898055143380335820529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (701281908315811809378690260278229096355765509386602028361940721 : Int) * (888445676708388962641 : Int) * (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 : Int) = (623050879596991808022972407351054825804412222088467547104817555635994043834725604161 : Int) * 1498248049010687857669808995548566710545463593295260898055143380335820529 * 1144268405989692490678609 := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogP3 * (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (623050879596991808022972407351054825804412222088467547104817555635994043834725604161) (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (623050879596991808022972407351054825804412222088467547104817555635994043834725604161 : Int) * 1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 = (623050879596991808022972407351054825804412222088467547104817555635994043834725604161 : Int) * 1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 := rfl
  have hBridge19 : (q11EdgeS003G001082F01LogP3 * (q11EdgeS003G001082F01LogY ^ 2)) = q11EdgeS003G001082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 3 q11EdgeS003G001082F01LogP3 q11EdgeS003G001082F01LogP4 q11EdgeS003G001082F01LogP3_exact hBridge19
theorem q11EdgeS003G001082F01LogP5_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F01LogP5 := by
  have hBridge1 : q11EdgeS003G001082F01LogP5 = N3.frac (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201) (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049) := rfl
  have hBridge2 : q11EdgeS003G001082F01LogP4 = N3.frac (623050879596991808022972407351054825804412222088467547104817555635994043834725604161) (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161) := rfl
  have hBridge3 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt4 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge8 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge10 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge9.trans hBridge8
  have hInt11 : (1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (623050879596991808022972407351054825804412222088467547104817555635994043834725604161 : Int) * (888445676708388962641 : Int) * (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 : Int) = (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201 : Int) * 1714397906818626466128453668752103268946265622236603310605707084841512433244964294725438043364161 * 1144268405989692490678609 := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogP4 * (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201) (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201 : Int) * 1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 = (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201 : Int) * 1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 := rfl
  have hBridge19 : (q11EdgeS003G001082F01LogP4 * (q11EdgeS003G001082F01LogY ^ 2)) = q11EdgeS003G001082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 4 q11EdgeS003G001082F01LogP4 q11EdgeS003G001082F01LogP5 q11EdgeS003G001082F01LogP4_exact hBridge19
theorem q11EdgeS003G001082F01LogP6_exact : (q11EdgeS003G001082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F01LogP6 := by
  have hBridge1 : q11EdgeS003G001082F01LogP6 = N3.frac (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841) (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841) := rfl
  have hBridge2 : q11EdgeS003G001082F01LogP5 = N3.frac (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201) (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049) := rfl
  have hBridge3 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hInt4 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge8 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge10 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge9.trans hBridge8
  have hInt11 : (1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553546860347306360715707563007923718765643471204755214057592708296663849337263545376264010220492783149201 : Int) * (888445676708388962641 : Int) * (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 : Int) = (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841 : Int) * 1961731360067415065101112459450218806782297486941775949953611697124761898791150242368808306426473960190344262020199932049 * 1144268405989692490678609 := rfl
  have hBridge15 : (q11EdgeS003G001082F01LogP5 * (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841) (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841 : Int) * 2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 = (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841 : Int) * 2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 := rfl
  have hBridge19 : (q11EdgeS003G001082F01LogP5 * (q11EdgeS003G001082F01LogY ^ 2)) = q11EdgeS003G001082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01LogY ^ 2) 5 q11EdgeS003G001082F01LogP5 q11EdgeS003G001082F01LogP6 q11EdgeS003G001082F01LogP5_exact hBridge19
def q11EdgeS003G001082F01LogPositive : QI := ⟨((1493601478545 : Rat) / 549755813888), ((746800739273 : Rat) / 274877906944)⟩
theorem q11EdgeS003G001082F01LogPositive_exact : logPos q11EdgeS003G001082F01LogArgument q11EdgeS003G001082F01LogK = q11EdgeS003G001082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082F01LogArgument q11EdgeS003G001082F01LogK q11EdgeS003G001082F01LogDown q11EdgeS003G001082F01LogUp q11EdgeS003G001082F01LogY q11EdgeS003G001082F01LogH0 q11EdgeS003G001082F01LogP6 q11EdgeS003G001082F01LogPositive
    q11EdgeS003G001082F01LogDown_exact q11EdgeS003G001082F01LogUp_exact q11EdgeS003G001082F01LogY_exact q11EdgeS003G001082F01LogH0_exact q11EdgeS003G001082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01LogDown = N3.frac (519949008009) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082F01LogUp = N3.frac (1039898016019) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082F01LogY = N3.frac (-29806805879) (1069704821897) := rfl
  have hBridge7 : q11EdgeS003G001082F01LogH0 = N3.frac (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572) (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785) := rfl
  have hBridge8 : q11EdgeS003G001082F01LogP6 = N3.frac (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841) (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (519949008009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519949008008 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1069704821897 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069704821896 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29806805879 : Int) * 1 < (0 : Int) * 1069704821897 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29806805878 rfl
  have hBridge16 : q11EdgeS003G001082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082F01LogY) = N3.frac (29806805879) (1069704821897) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29806805879) (1069704821897))
  have hInt18 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29806805879 : Int) * (6799159220211319763919412598220795491096006837991979622028959131317701062213718139179876787380658024141303332442032456918572 : Int) * (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) = (-202661219017251821561542039514874271984057148772083538752740976943611185037956398585355691664593430604863524096155464463589306113884788 : Int) * 1069704821897 * 6797399162633593200575354671995008165500660792253253666589264530537299979311335589807920781767732272059542867899992764549785 := rfl
  have hBridge22 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0) = N3.frac (-202661219017251821561542039514874271984057148772083538752740976943611185037956398585355691664593430604863524096155464463589306113884788) (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-202661219017251821561542039514874271984057148772083538752740976943611185037956398585355691664593430604863524096155464463589306113884788 : Int) * (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) = (-405322438034503643123084079029748543968114297544167077505481953887222370075912797170711383329186861209727048192310928927178612227769576 : Int) * 1 * 7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) = N3.frac (-405322438034503643123084079029748543968114297544167077505481953887222370075912797170711383329186861209727048192310928927178612227769576) (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2401216921284794847308400846313696426270523586599705354857716930361175587910942942707134394105378476657281015847783837298829233214992708821836355728535798377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29806805879 : Int) * (491796314931066680599777499480908416548677228149148484125513557247894321229166680875081591169534114002350795639765461517999841 : Int) * (2401216921284794847308400846313696426270523586599705354857716930361175587910942942707134394105378476657281015847783837298829233214992708821836355728535798377 : Int) = (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * 1069704821897 * 2244747216364332524803676257868149612614294634542628716144655920906071364577122840396598723256225674144593376699462008313611042197671467697839841 := rfl
  have hBridge32 : ((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) = N3.frac (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239) (2401216921284794847308400846313696426270523586599705354857716930361175587910942942707134394105378476657281015847783837298829233214992708821836355728535798377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1069704821897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29806805879 : Int) * (-29806805879 : Int) * (1144268405989692490678609 : Int) = (888445676708388962641 : Int) * 1069704821897 * 1069704821897 := rfl
  have hBridge37 : (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) = N3.frac (888445676708388962641) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082F01LogY ^ 2) = (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogY) := pow_two q11EdgeS003G001082F01LogY
  have hBridge39 : (q11EdgeS003G001082F01LogY ^ 2) = N3.frac (888445676708388962641) (1144268405989692490678609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1144268405989692490678609 - (888445676708388962641 : Int) * 1) * (1144268405989692490678609 : Int) = (1143379960312984101715968 : Int) * 1 * 1144268405989692490678609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2)) = N3.frac (1143379960312984101715968) (1144268405989692490678609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2401216921284794847308400846313696426270523586599705354857716930361175587910942942707134394105378476657281015847783837298829233214992708821836355728535798377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1144268405989692490678609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2399352541580358857644481674270973274136931401005310212436860912592838466782352556422919336682175387428375875956924875667701923906776318398316156749038485504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1143379960312984101715968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * 1144268405989692490678609 * (2399352541580358857644481674270973274136931401005310212436860912592838466782352556422919336682175387428375875956924875667701923906776318398316156749038485504 : Int) = (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * 2401216921284794847308400846313696426270523586599705354857716930361175587910942942707134394105378476657281015847783837298829233214992708821836355728535798377 * (1143379960312984101715968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))) = N3.frac (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239) (2399352541580358857644481674270973274136931401005310212436860912592838466782352556422919336682175387428375875956924875667701923906776318398316156749038485504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2399352541580358857644481674270973274136931401005310212436860912592838466782352556422919336682175387428375875956924875667701923906776318398316156749038485504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * (1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 : Int) = (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * 1 * 2399352541580358857644481674270973274136931401005310212436860912592838466782352556422919336682175387428375875956924875667701923906776318398316156749038485504 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2)))) = N3.frac (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239) (1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G001082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G001082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1039898016019 : Int) * 549755813888 - (519949008009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G001082F01LogUp - q11EdgeS003G001082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039898016018 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (519949008009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1039898016018 : Int) = (1 : Int) * 1099511627776 * (519949008009 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082F01LogUp - q11EdgeS003G001082F01LogDown) / q11EdgeS003G001082F01LogDown) = N3.frac (1) (1039898016018) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-405322438034503643123084079029748543968114297544167077505481953887222370075912797170711383329186861209727048192310928927178612227769576 : Int) * 1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 - (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * 7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145) * (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 : Int) = (-25746530728547374076059299668010303507369561060237274653400341592909796939478541802556222995140816795685483301367212713071612755430120840774410859973842771991 : Int) * 7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 * 1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) = N3.frac (-25746530728547374076059299668010303507369561060237274653400341592909796939478541802556222995140816795685483301367212713071612755430120840774410859973842771991) (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (44047867227003009805351516942707286383758477658607694234284946982776775823173796378270337325221897323604808437510303360560667071538395051162324922007552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25746530728547374076059299668010303507369561060237274653400341592909796939478541802556222995140816795685483301367212713071612755430120840774410859973842771991 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520) * (44047867227003009805351516942707286383758477658607694234284946982776775823173796378270337325221897323604808437510303360560667071538395051162324922007552000000000000000000000 : Int) = (119671239403065818291294112391957684500309318413562900854620639368906520055558341994874638484121470514493977245619883930736924423817793871594807754332383656266432938875134361 : Int) * 461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogK : Rat) * L2.lo)) = N3.frac (119671239403065818291294112391957684500309318413562900854620639368906520055558341994874638484121470514493977245619883930736924423817793871594807754332383656266432938875134361) (44047867227003009805351516942707286383758477658607694234284946982776775823173796378270337325221897323604808437510303360560667071538395051162324922007552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-405322438034503643123084079029748543968114297544167077505481953887222370075912797170711383329186861209727048192310928927178612227769576 : Int) * 1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 + (14658877291157853815042463217619460438643693293669463325476295672070739514384239929778298836276743914936325915295688724555865925039865239 : Int) * 7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145) * (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 : Int) = (-25746530728547374064771964153818756069786864382670290115644697756784310178861794135061753569064952049756193197434119898570641800652440522866394097693146537961 : Int) * 7271210660627784752090609967334027063349945052613077630737631434090621792084494021808679348300737054905032452886198358610316418814642145 * 1199676270790179428822240837135486637068465700502655106218430456296419233391176278211459668341087693714187937978462437833850961953388159199158078374519242752 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) = N3.frac (-25746530728547374064771964153818756069786864382670290115644697756784310178861794135061753569064952049756193197434119898570641800652440522866394097693146537961) (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039898016018 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (153958454751406360032187574099054118423786431564507405298031908558040468285200955703803990770439587359987452040569346188677540117351480430558620058063302819840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25746530728547374064771964153818756069786864382670290115644697756784310178861794135061753569064952049756193197434119898570641800652440522866394097693146537961 : Int) * 1039898016018 + (1 : Int) * 461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520) * (153958454751406360032187574099054118423786431564507405298031908558040468285200955703803990770439587359987452040569346188677540117351480430558620058063302819840 : Int) = (-8582176909367739861046783237813213149480285048232001609727514753222966604256232770485199333131869167068824061018425289942676711577479278160699770763051027107 : Int) * 461875364254219080096562722297162355271359294693522215894095725674121404855602867111411972311318762079962356121708038566032620352054441291675860174189908459520 * 1039898016018 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogUp - q11EdgeS003G001082F01LogDown) / q11EdgeS003G001082F01LogDown)) = N3.frac (-8582176909367739861046783237813213149480285048232001609727514753222966604256232770485199333131869167068824061018425289942676711577479278160699770763051027107) (153958454751406360032187574099054118423786431564507405298031908558040468285200955703803990770439587359987452040569346188677540117351480430558620058063302819840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (153958454751406360032187574099054118423786431564507405298031908558040468285200955703803990770439587359987452040569346188677540117351480430558620058063302819840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14682622409001003268450505647569095461252825886202564744761648994258925274391265459423445775073965774534936145836767786853555690512798350387441640669184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8582176909367739861046783237813213149480285048232001609727514753222966604256232770485199333131869167068824061018425289942676711577479278160699770763051027107 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 153958454751406360032187574099054118423786431564507405298031908558040468285200955703803990770439587359987452040569346188677540117351480430558620058063302819840) * (14682622409001003268450505647569095461252825886202564744761648994258925274391265459423445775073965774534936145836767786853555690512798350387441640669184000000000000000000000 : Int) = (39890413134369392054903876093758956597813873146468202034970924058943437504070843586920859014079703376292706357656744830358106126514313552461319395292957391845989713472877773 : Int) * 153958454751406360032187574099054118423786431564507405298031908558040468285200955703803990770439587359987452040569346188677540117351480430558620058063302819840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogUp - q11EdgeS003G001082F01LogDown) / q11EdgeS003G001082F01LogDown)) + ((q11EdgeS003G001082F01LogK : Rat) * L2.hi)) = N3.frac (39890413134369392054903876093758956597813873146468202034970924058943437504070843586920859014079703376292706357656744830358106126514313552461319395292957391845989713472877773) (14682622409001003268450505647569095461252825886202564744761648994258925274391265459423445775073965774534936145836767786853555690512798350387441640669184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (44047867227003009805351516942707286383758477658607694234284946982776775823173796378270337325221897323604808437510303360560667071538395051162324922007552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987202957090 : Int) * 44047867227003009805351516942707286383758477658607694234284946982776775823173796378270337325221897323604808437510303360560667071538395051162324922007552000000000000000000000 ≤ (119671239403065818291294112391957684500309318413562900854620639368906520055558341994874638484121470514493977245619883930736924423817793871594807754332383656266432938875134361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25199245449907727474044620394126854248031365545903834847619189105759073149628931401278449209420699206062870826951856017309171885725354455423316339700463371742491673819611136 rfl
  have hInt115 : (119671239403065818291294112391957684500309318413562900854620639368906520055558341994874638484121470514493977245619883930736924423817793871594807754332383656266432938875134361 : Int) * 1099511627776 < ((2987202957090 : Int)+1) * 44047867227003009805351516942707286383758477658607694234284946982776775823173796378270337325221897323604808437510303360560667071538395051162324922007552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18848621777095282331306896548580432135727112112703859386665757877017702673544864976991888115801198117541937610558447343251495185813040595739008582307088628257508326180388863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogK : Rat) * L2.lo))) = N3.frac (2987202957090) 1099511627776 := root129_rdn_cert (2987202957090 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14682622409001003268450505647569095461252825886202564744761648994258925274391265459423445775073965774534936145836767786853555690512798350387441640669184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987202957092 : Int)-1) * 14682622409001003268450505647569095461252825886202564744761648994258925274391265459423445775073965774534936145836767786853555690512798350387441640669184000000000000000000000 < (39890413134369392054903876093758956597813873146468202034970924058943437504070843586920859014079703376292706357656744830358106126514313552461319395292957391845989713472877773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9241450857775791068124925843158527503973622714534861260132279032673103345558347021336140931549175411096388010081094892629440571250045038024481419611875358315678218319822847 rfl
  have hInt119 : (39890413134369392054903876093758956597813873146468202034970924058943437504070843586920859014079703376292706357656744830358106126514313552461319395292957391845989713472877773 : Int) * 1099511627776 ≤ (2987202957092 : Int) * 14682622409001003268450505647569095461252825886202564744761648994258925274391265459423445775073965774534936145836767786853555690512798350387441640669184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5441171551225212200325579804410567957279203171667703484629369961585821928832918438087304843524790363438548135755672894224115119262753312362960221057308641684321781680177152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogUp - q11EdgeS003G001082F01LogDown) / q11EdgeS003G001082F01LogDown)) + ((q11EdgeS003G001082F01LogK : Rat) * L2.hi))) = N3.frac (2987202957092) 1099511627776 := root129_rup_cert (2987202957092 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082F01LogPositive.lo = N3.frac (1493601478545) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G001082F01LogPositive.hi = N3.frac (746800739273) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987202957090 : Int) * 549755813888 = (1493601478545 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogK : Rat) * L2.lo))) = q11EdgeS003G001082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987202957092 : Int) * 274877906944 = (746800739273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082F01LogY * q11EdgeS003G001082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F01LogY) * q11EdgeS003G001082F01LogP6) / ((1 : Rat) - (q11EdgeS003G001082F01LogY ^ 2))))) + ((q11EdgeS003G001082F01LogUp - q11EdgeS003G001082F01LogDown) / q11EdgeS003G001082F01LogDown)) + ((q11EdgeS003G001082F01LogK : Rat) * L2.hi))) = q11EdgeS003G001082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082F01LogValue : QI := ⟨((1493601478545 : Rat) / 549755813888), ((746800739273 : Rat) / 274877906944)⟩
theorem q11EdgeS003G001082F01LogValue_exact : logI q11EdgeS003G001082F01LogArgument = q11EdgeS003G001082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082F01LogArgument q11EdgeS003G001082F01LogK q11EdgeS003G001082F01LogPositive q11EdgeS003G001082F01LogValue q11EdgeS003G001082F01LogK_exact q11EdgeS003G001082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01LogArgument = N3.frac (384950512880723042703744060760110042524894921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (384950512880723042703744060760110042524894921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384950512880723042703744060760110042524894920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F01LogPositive.lo = N3.frac (1493601478545) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082F01LogPositive.hi = N3.frac (746800739273) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G001082F01LogValue.lo = N3.frac (1493601478545) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082F01LogValue.hi = N3.frac (746800739273) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1493601478545 : Int) * 549755813888 = (1493601478545 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082F01LogPositive.lo = q11EdgeS003G001082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746800739273 : Int) * 274877906944 = (746800739273 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G001082F01LogPositive.hi = q11EdgeS003G001082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082F01AtanMagnitude : Rat := ((19590951015158668989661 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082F01AtanReduced : Rat := ((1070117377850000000000 : Rat) / 19590951015158668989661)
def q11EdgeS003G001082F01AtanRatio : Rat := ((1070117377850000000000 : Rat) / 19590951015158668989661)
def q11EdgeS003G001082F01AtanDown : Rat := ((15014667985 : Rat) / 274877906944)
def q11EdgeS003G001082F01AtanUp : Rat := ((60058671941 : Rat) / 1099511627776)
def q11EdgeS003G001082F01AtanIndex : Nat := 0
theorem q11EdgeS003G001082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082F01AtanArgument = q11EdgeS003G001082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082F01AtanArgument = N3.frac (19590951015158668989661) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (19590951015158668989661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19590951015158668989661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082F01AtanMagnitude = N3.frac (19590951015158668989661) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19590951015158668989661 : Int) * 1070117377850000000000 = (19590951015158668989661 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082F01AtanArgument = q11EdgeS003G001082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082F01AtanMagnitude = q11EdgeS003G001082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G001082F01AtanMagnitude = N3.frac (19590951015158668989661) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (19590951015158668989661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18520833637308668989660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (19590951015158668989661 : Int) = (1070117377850000000000 : Int) * 1 * (19590951015158668989661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082F01AtanMagnitude) = N3.frac (1070117377850000000000) (19590951015158668989661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082F01AtanReduced = N3.frac (1070117377850000000000) (19590951015158668989661) := rfl
  have hInt14 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 19590951015158668989661 = (1070117377850000000000 : Int) * 19590951015158668989661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082F01AtanMagnitude) = q11EdgeS003G001082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082F01AtanIndex_exact : atIdx q11EdgeS003G001082F01AtanReduced = q11EdgeS003G001082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G001082F01AtanReduced = N3.frac (1070117377850000000000) (19590951015158668989661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19590951015158668989661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19590951015158668989660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 19590951015158668989661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11030011992358668989660 rfl
  have hBridge13 : q11EdgeS003G001082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082F01AtanIndex]
theorem q11EdgeS003G001082F01AtanRatio_exact : (q11EdgeS003G001082F01AtanReduced - (q11EdgeS003G001082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082F01AtanReduced * ((q11EdgeS003G001082F01AtanIndex : Rat) / 4)) = q11EdgeS003G001082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G001082F01AtanReduced = N3.frac (1070117377850000000000) (19590951015158668989661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 19590951015158668989661) * (19590951015158668989661 : Int) = (1070117377850000000000 : Int) * 19590951015158668989661 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082F01AtanReduced - ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (19590951015158668989661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19590951015158668989661 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082F01AtanReduced * ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082F01AtanReduced * ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (19590951015158668989661 : Int) = (1070117377850000000000 : Int) * 19590951015158668989661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F01AtanReduced - ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F01AtanReduced * ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (19590951015158668989661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082F01AtanRatio = N3.frac (1070117377850000000000) (19590951015158668989661) := rfl
  have hInt35 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19590951015158668989661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 19590951015158668989661 = (1070117377850000000000 : Int) * 19590951015158668989661 := rfl
  have hBridge38 : ((q11EdgeS003G001082F01AtanReduced - ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F01AtanReduced * ((q11EdgeS003G001082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082F01AtanDown_exact : rdn q11EdgeS003G001082F01AtanRatio = q11EdgeS003G001082F01AtanDown := by
  have hBridge1 : q11EdgeS003G001082F01AtanRatio = N3.frac (1070117377850000000000) (19590951015158668989661) := rfl
  have hInt2 : 0 < (19590951015158668989661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60058671940 : Int) * 19590951015158668989661 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19213879264498749187660 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((60058671940 : Int)+1) * 19590951015158668989661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377071750659919802000 rfl
  have hBridge5 : (rdn q11EdgeS003G001082F01AtanRatio) = N3.frac (60058671940) 1099511627776 := root129_rdn_cert (60058671940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60058671940 : Int) * 274877906944 = (15014667985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082F01AtanRatio) = q11EdgeS003G001082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082F01AtanUp_exact : rup q11EdgeS003G001082F01AtanRatio = q11EdgeS003G001082F01AtanUp := by
  have hBridge1 : q11EdgeS003G001082F01AtanRatio = N3.frac (1070117377850000000000) (19590951015158668989661) := rfl
  have hInt2 : 0 < (19590951015158668989661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60058671941 : Int)-1) * 19590951015158668989661 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19213879264498749187659 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (60058671941 : Int) * 19590951015158668989661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377071750659919802001 rfl
  have hBridge5 : (rup q11EdgeS003G001082F01AtanRatio) = N3.frac (60058671941) 1099511627776 := root129_rup_cert (60058671941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F01AtanUp = N3.frac (60058671941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60058671941 : Int) * 1099511627776 = (60058671941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082F01AtanRatio) = q11EdgeS003G001082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082F01AtanH0 : Rat := ((1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS003G001082F01AtanH1 : Rat := ((7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711 : Rat) / (693 * 2 ^ 304))
def q11EdgeS003G001082F01AtanH2 : Rat := ((298296280489892824964833873242600273363622920365267855163058249417668133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G001082F01AtanH3 : Rat := ((563881686808685266090336693039631668771291201279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G001082F01AtanH4 : Rat := ((829107538692759501968471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G001082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F01AtanP1 : Rat := ((225440254699783960225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G001082F01AtanP2 : Rat := ((50823308439103463966197385288184382050625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G001082F01AtanP3 : Rat := ((11457619599197164500071871216285342099331760630130768936390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G001082F01AtanP4 : Rat := ((2583008680696245378853754669705732796208589554613175382109863289150592680062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G001082F01AtanP5 : Rat := ((582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G001082F01AtanP6 : Rat := ((131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G001082F01AtanH6_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 6 0 = q11EdgeS003G001082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082F01AtanH5_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 5 1 = q11EdgeS003G001082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-225440254699783960225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH6)) = q11EdgeS003G001082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F01AtanDown ^ 2) 5 0 q11EdgeS003G001082F01AtanH6 q11EdgeS003G001082F01AtanH5 q11EdgeS003G001082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_367d1bd75ac758ca : q11EdgeS003G001082F01AtanH4 = N3.frac (829107538692759501968471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanH4_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 4 2 = q11EdgeS003G001082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH4 = N3.frac (829107538692759501968471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_367d1bd75ac758ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225440254699783960225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-225440254699783960225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH5) = N3.frac (-225440254699783960225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-225440254699783960225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829107538692759501968471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH5)) = N3.frac (829107538692759501968471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829107538692759501968471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829107538692759501968471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH5)) = q11EdgeS003G001082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F01AtanDown ^ 2) 4 1 q11EdgeS003G001082F01AtanH5 q11EdgeS003G001082F01AtanH4 q11EdgeS003G001082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd2706f1e562effb : q11EdgeS003G001082F01AtanH3 = N3.frac (563881686808685266090336693039631668771291201279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanH3_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 3 3 = q11EdgeS003G001082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH3 = N3.frac (563881686808685266090336693039631668771291201279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd2706f1e562effb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F01AtanH4 = N3.frac (829107538692759501968471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_367d1bd75ac758ca
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-225440254699783960225 : Int) * (829107538692759501968471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-186914214696406686963507266052629319468065975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH4) = N3.frac (-186914214696406686963507266052629319468065975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-186914214696406686963507266052629319468065975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563881686808685266090336693039631668771291201279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH4)) = N3.frac (563881686808685266090336693039631668771291201279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563881686808685266090336693039631668771291201279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563881686808685266090336693039631668771291201279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH4)) = q11EdgeS003G001082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F01AtanDown ^ 2) 3 2 q11EdgeS003G001082F01AtanH4 q11EdgeS003G001082F01AtanH3 q11EdgeS003G001082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4c5fb2a2228f625 : q11EdgeS003G001082F01AtanH2 = N3.frac (298296280489892824964833873242600273363622920365267855163058249417668133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanH2_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 2 4 = q11EdgeS003G001082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH2 = N3.frac (298296280489892824964833873242600273363622920365267855163058249417668133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f4c5fb2a2228f625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F01AtanH3 = N3.frac (563881686808685266090336693039631668771291201279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd2706f1e562effb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-225440254699783960225 : Int) * (563881686808685266090336693039631668771291201279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-127121631094693815686798008454678309133147398372402501483716205127775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH3) = N3.frac (-127121631094693815686798008454678309133147398372402501483716205127775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-127121631094693815686798008454678309133147398372402501483716205127775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298296280489892824964833873242600273363622920365267855163058249417668133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH3)) = N3.frac (298296280489892824964833873242600273363622920365267855163058249417668133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298296280489892824964833873242600273363622920365267855163058249417668133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298296280489892824964833873242600273363622920365267855163058249417668133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH3)) = q11EdgeS003G001082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F01AtanDown ^ 2) 2 3 q11EdgeS003G001082F01AtanH3 q11EdgeS003G001082F01AtanH2 q11EdgeS003G001082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba9e1e90ef3e5c9f : q11EdgeS003G001082F01AtanH1 = N3.frac (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanH1_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 1 5 = q11EdgeS003G001082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH1 = N3.frac (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ba9e1e90ef3e5c9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F01AtanH2 = N3.frac (298296280489892824964833873242600273363622920365267855163058249417668133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f4c5fb2a2228f625
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-225440254699783960225 : Int) * (298296280489892824964833873242600273363622920365267855163058249417668133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-13449597889927927074890858718263960684899413399686277342556401278882214178215477639104401985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH2) = N3.frac (-13449597889927927074890858718263960684899413399686277342556401278882214178215477639104401985) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-13449597889927927074890858718263960684899413399686277342556401278882214178215477639104401985 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH2)) = N3.frac (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH2)) = q11EdgeS003G001082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F01AtanDown ^ 2) 1 4 q11EdgeS003G001082F01AtanH2 q11EdgeS003G001082F01AtanH1 q11EdgeS003G001082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_399198da81abb8e9 : q11EdgeS003G001082F01AtanH0 = N3.frac (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanH0_exact : hsum (-q11EdgeS003G001082F01AtanDown ^ 2) 0 6 = q11EdgeS003G001082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge8 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (-225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F01AtanH0 = N3.frac (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_399198da81abb8e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F01AtanH1 = N3.frac (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ba9e1e90ef3e5c9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-225440254699783960225 : Int) * (7515435370642332647773284405642797722561327769589614105008618699534911069747076988414732299711 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-1694281664137372741749634013112950341180799589996112856632812153244750234748722186056573031059679780018985202994975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH1) = N3.frac (-1694281664137372741749634013112950341180799589996112856632812153244750234748722186056573031059679780018985202994975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-1694281664137372741749634013112950341180799589996112856632812153244750234748722186056573031059679780018985202994975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH1)) = N3.frac (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F01AtanDown ^ 2)) * q11EdgeS003G001082F01AtanH1)) = q11EdgeS003G001082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F01AtanDown ^ 2) 0 5 q11EdgeS003G001082F01AtanH1 q11EdgeS003G001082F01AtanH0 q11EdgeS003G001082F01AtanH1_exact hBridge33
theorem q11EdgeS003G001082F01AtanP0_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecb2e5c45d018216 : q11EdgeS003G001082F01AtanP1 = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanP1_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP1 = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ecb2e5c45d018216
  have hBridge2 : q11EdgeS003G001082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge10 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (225440254699783960225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01AtanP0 * (q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225440254699783960225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (225440254699783960225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F01AtanP0 * (q11EdgeS003G001082F01AtanDown ^ 2)) = q11EdgeS003G001082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01AtanDown ^ 2) 0 q11EdgeS003G001082F01AtanP0 q11EdgeS003G001082F01AtanP1 q11EdgeS003G001082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de21ef3856fc6870 : q11EdgeS003G001082F01AtanP2 = N3.frac (50823308439103463966197385288184382050625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanP2_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP2 = N3.frac (50823308439103463966197385288184382050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_de21ef3856fc6870
  have hBridge2 : q11EdgeS003G001082F01AtanP1 = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ecb2e5c45d018216
  have hBridge3 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge10 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225440254699783960225 : Int) * (225440254699783960225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (50823308439103463966197385288184382050625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01AtanP1 * (q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (50823308439103463966197385288184382050625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50823308439103463966197385288184382050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (50823308439103463966197385288184382050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F01AtanP1 * (q11EdgeS003G001082F01AtanDown ^ 2)) = q11EdgeS003G001082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01AtanDown ^ 2) 1 q11EdgeS003G001082F01AtanP1 q11EdgeS003G001082F01AtanP2 q11EdgeS003G001082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3d0a432d8269da6 : q11EdgeS003G001082F01AtanP3 = N3.frac (11457619599197164500071871216285342099331760630130768936390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanP3_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP3 = N3.frac (11457619599197164500071871216285342099331760630130768936390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d3d0a432d8269da6
  have hBridge2 : q11EdgeS003G001082F01AtanP2 = N3.frac (50823308439103463966197385288184382050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_de21ef3856fc6870
  have hBridge3 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge10 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50823308439103463966197385288184382050625 : Int) * (225440254699783960225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (11457619599197164500071871216285342099331760630130768936390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01AtanP2 * (q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (11457619599197164500071871216285342099331760630130768936390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11457619599197164500071871216285342099331760630130768936390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (11457619599197164500071871216285342099331760630130768936390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F01AtanP2 * (q11EdgeS003G001082F01AtanDown ^ 2)) = q11EdgeS003G001082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01AtanDown ^ 2) 2 q11EdgeS003G001082F01AtanP2 q11EdgeS003G001082F01AtanP3 q11EdgeS003G001082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34951f7cf3b06110 : q11EdgeS003G001082F01AtanP4 = N3.frac (2583008680696245378853754669705732796208589554613175382109863289150592680062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanP4_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP4 = N3.frac (2583008680696245378853754669705732796208589554613175382109863289150592680062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34951f7cf3b06110
  have hBridge2 : q11EdgeS003G001082F01AtanP3 = N3.frac (11457619599197164500071871216285342099331760630130768936390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d3d0a432d8269da6
  have hBridge3 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge10 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11457619599197164500071871216285342099331760630130768936390625 : Int) * (225440254699783960225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2583008680696245378853754669705732796208589554613175382109863289150592680062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01AtanP3 * (q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (2583008680696245378853754669705732796208589554613175382109863289150592680062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2583008680696245378853754669705732796208589554613175382109863289150592680062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2583008680696245378853754669705732796208589554613175382109863289150592680062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F01AtanP3 * (q11EdgeS003G001082F01AtanDown ^ 2)) = q11EdgeS003G001082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01AtanDown ^ 2) 3 q11EdgeS003G001082F01AtanP3 q11EdgeS003G001082F01AtanP4 q11EdgeS003G001082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1aba7e2bcf2f4f21 : q11EdgeS003G001082F01AtanP5 = N3.frac (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanP5_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP5 = N3.frac (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1aba7e2bcf2f4f21
  have hBridge2 : q11EdgeS003G001082F01AtanP4 = N3.frac (2583008680696245378853754669705732796208589554613175382109863289150592680062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34951f7cf3b06110
  have hBridge3 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge10 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2583008680696245378853754669705732796208589554613175382109863289150592680062890625 : Int) * (225440254699783960225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01AtanP4 * (q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F01AtanP4 * (q11EdgeS003G001082F01AtanDown ^ 2)) = q11EdgeS003G001082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01AtanDown ^ 2) 4 q11EdgeS003G001082F01AtanP4 q11EdgeS003G001082F01AtanP5 q11EdgeS003G001082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_259d60294afe8b88 : q11EdgeS003G001082F01AtanP6 = N3.frac (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanP6_exact : (q11EdgeS003G001082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G001082F01AtanP6 = N3.frac (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_259d60294afe8b88
  have hBridge2 : q11EdgeS003G001082F01AtanP5 = N3.frac (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1aba7e2bcf2f4f21
  have hBridge3 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15014667985 : Int) * (15014667985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (225440254699783960225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F01AtanDown ^ 2) = (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanDown) := pow_two q11EdgeS003G001082F01AtanDown
  have hBridge10 : (q11EdgeS003G001082F01AtanDown ^ 2) = N3.frac (225440254699783960225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (582314134867914498928287783094782420710659197690250793578171422666702806559064820534524753623525390625 : Int) * (225440254699783960225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F01AtanP5 * (q11EdgeS003G001082F01AtanDown ^ 2)) = N3.frac (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F01AtanP5 * (q11EdgeS003G001082F01AtanDown ^ 2)) = q11EdgeS003G001082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F01AtanDown ^ 2) 5 q11EdgeS003G001082F01AtanP5 q11EdgeS003G001082F01AtanP6 q11EdgeS003G001082F01AtanP5_exact hBridge19
def q11EdgeS003G001082F01AtanSeries : QI := ⟨((25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Rat) / (9009 * 2 ^ 494)), ((25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G001082F01AtanShifted : QI := ⟨((25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Rat) / (9009 * 2 ^ 494)), ((25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G001082F01AtanPositive : QI := ⟨((66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563 : Rat) / (859165191650390625 * 2 ^ 494)), ((66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G001082F01AtanValue : QI := ⟨((52097180607 : Rat) / 34359738368), ((833554889713 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_baa48ea9f6948fd2 : q11EdgeS003G001082F01AtanSeries.lo = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c063bcacc16d001 : q11EdgeS003G001082F01AtanSeries.hi = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanSeries_exact : atser q11EdgeS003G001082F01AtanRatio = q11EdgeS003G001082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082F01AtanRatio q11EdgeS003G001082F01AtanDown q11EdgeS003G001082F01AtanUp q11EdgeS003G001082F01AtanH0 q11EdgeS003G001082F01AtanP6 q11EdgeS003G001082F01AtanSeries
    q11EdgeS003G001082F01AtanDown_exact q11EdgeS003G001082F01AtanUp_exact q11EdgeS003G001082F01AtanH0_exact q11EdgeS003G001082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01AtanDown = N3.frac (15014667985) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G001082F01AtanUp = N3.frac (60058671941) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082F01AtanH0 = N3.frac (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_399198da81abb8e9
  have hBridge7 : q11EdgeS003G001082F01AtanP6 = N3.frac (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_259d60294afe8b88
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15014667985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15014667985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (15014667985 : Int) * (1704905111717198508140086290324357322591335407562038545948877645918148073993224212420823834133643228912418089627168993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (25598584198363068814060715518470543157212440982318667057194564636849383817075474689161782969691363200563310259259914865381789105 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanH0) = N3.frac (25598584198363068814060715518470543157212440982318667057194564636849383817075474689161782969691363200563310259259914865381789105) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15014667985 : Int) * (131277046879906992481539890952718398132298518934343504457969407585104634320816059360792161712303617866912235327402587890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) = N3.frac (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) / (13 : Rat)) = N3.frac (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((25598584198363068814060715518470543157212440982318667057194564636849383817075474689161782969691363200563310259259914865381789105 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanH0) - ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) / (13 : Rat))) = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((25598584198363068814060715518470543157212440982318667057194564636849383817075474689161782969691363200563310259259914865381789105 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1971081272953083659790212704188172081157506366706403733377778042177486715811889105558345634700667911786001130575137629607515869140625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25144266373671387951172827283275607897096365094169978838986622955283873197098568885115821627338246056850108944798020836943081580910127585128159467525765 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanH0) + ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) / (13 : Rat))) = N3.frac (25144266373671387951172827283275607897096365094169978838986622955283873197098568885115821627338246056850108944798020836943081580910127585128159467525765) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60058671941 : Int) * 274877906944 - (15014667985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G001082F01AtanUp - q11EdgeS003G001082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((25144266373671387951172827283275607897096365094169978838986622955283873197098568885115821627338246056850108944798020836943081580910127585128159467525765 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanH0) + ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F01AtanUp - q11EdgeS003G001082F01AtanDown)) = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082F01AtanSeries.lo = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_baa48ea9f6948fd2
  have hBridge52 : q11EdgeS003G001082F01AtanSeries.hi = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c063bcacc16d001
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanH0) - ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) / (13 : Rat))) = q11EdgeS003G001082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanH0) + ((q11EdgeS003G001082F01AtanDown * q11EdgeS003G001082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F01AtanUp - q11EdgeS003G001082F01AtanDown)) = q11EdgeS003G001082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3cb45a6e466e1ed2 : q11EdgeS003G001082F01AtanShifted.lo = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e78ac3ff082a8eeb : q11EdgeS003G001082F01AtanShifted.hi = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanShifted_exact : atanS q11EdgeS003G001082F01AtanReduced = q11EdgeS003G001082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082F01AtanReduced q11EdgeS003G001082F01AtanRatio q11EdgeS003G001082F01AtanIndex q11EdgeS003G001082F01AtanSeries q11EdgeS003G001082F01AtanShifted
    q11EdgeS003G001082F01AtanIndex_exact q11EdgeS003G001082F01AtanRatio_exact q11EdgeS003G001082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01AtanSeries.lo = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_baa48ea9f6948fd2
  have hBridge5 : q11EdgeS003G001082F01AtanSeries.hi = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c063bcacc16d001
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082F01AtanSeries.lo) = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082F01AtanSeries.hi) = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082F01AtanShifted.lo = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cb45a6e466e1ed2
  have hBridge17 : q11EdgeS003G001082F01AtanShifted.hi = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e78ac3ff082a8eeb
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082F01AtanSeries.lo) = q11EdgeS003G001082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082F01AtanSeries.hi) = q11EdgeS003G001082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7f13d658875e4d9a : q11EdgeS003G001082F01AtanPositive.lo = N3.frac (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6438db38675b932 : q11EdgeS003G001082F01AtanPositive.hi = N3.frac (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F01AtanPositive_exact : atanP q11EdgeS003G001082F01AtanMagnitude = q11EdgeS003G001082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082F01AtanMagnitude q11EdgeS003G001082F01AtanReduced q11EdgeS003G001082F01AtanShifted q11EdgeS003G001082F01AtanPositive
    q11EdgeS003G001082F01AtanReduced_exact q11EdgeS003G001082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01AtanMagnitude = N3.frac (19590951015158668989661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (19590951015158668989661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18520833637308668989660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082F01AtanShifted.lo = N3.frac (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3cb45a6e466e1ed2
  have hBridge24 : q11EdgeS003G001082F01AtanShifted.hi = N3.frac (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e78ac3ff082a8eeb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (25144266374090465715472291121800974820953199196569463960166274053208733690181345163299092148377967988106447886374783048600736108718333231596779591423621 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F01AtanShifted.hi) = N3.frac (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (25144266373671385219254182970301655427861557089363474354682798700208298735498202427119233512059945752983059249672295101545514603769372949111164838619515 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F01AtanShifted.lo) = N3.frac (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082F01AtanPositive.lo = N3.frac (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f13d658875e4d9a
  have hBridge46 : q11EdgeS003G001082F01AtanPositive.hi = N3.frac (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6438db38675b932
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F01AtanShifted.hi) = q11EdgeS003G001082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F01AtanShifted.lo) = q11EdgeS003G001082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082F01AtanValue_exact : atanI q11EdgeS003G001082F01AtanArgument = q11EdgeS003G001082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082F01AtanArgument q11EdgeS003G001082F01AtanMagnitude q11EdgeS003G001082F01AtanPositive q11EdgeS003G001082F01AtanValue
    q11EdgeS003G001082F01AtanMagnitude_exact q11EdgeS003G001082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01AtanArgument = N3.frac (19590951015158668989661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (19590951015158668989661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19590951015158668989661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F01AtanPositive.lo = N3.frac (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f13d658875e4d9a
  have hBridge10 : q11EdgeS003G001082F01AtanPositive.hi = N3.frac (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c6438db38675b932
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1667109779424 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1870829526101276949020478215281100752178478845350159959878636136174683765338407771099119173975878964848612730348493903303851206031024208546575625371384978296052645888 rfl
  have hInt13 : (66628326339988714537256524896525643058594853996162723634131138196497969854172762058326706287121153997979374210935413947269337356033162569987794235506829834411993383563 : Int) * 1099511627776 < ((1667109779424 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42072659051706182445537036539729266823585772197257223005887215503301838101891699215875627204928807235430888554765181511797853189116957295085249680228615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G001082F01AtanPositive.lo) = N3.frac (1667109779424) 1099511627776 := root129_rdn_cert (1667109779424 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1667109779426 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1871116230115598142823711193441687014649938983610055524324936680704399764340190021570190544761600180835177562491406986342350191929577669052228922666226466087675887615 rfl
  have hInt17 : (66628326340028681168051241972393054778889522111472770513426459100091327790528227701123761083911339551370076479502766810477386693603918351932917811880544328416968916341 : Int) * 1099511627776 ≤ (1667109779426 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42072372347691861251733803561568680561114312058997327441440914958772122102889916965404555834143086019444323722622268428759354203218403834579596382933773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G001082F01AtanPositive.hi) = N3.frac (1667109779426) 1099511627776 := root129_rup_cert (1667109779426 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082F01AtanValue.lo = N3.frac (52097180607) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G001082F01AtanValue.hi = N3.frac (833554889713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667109779424 : Int) * 34359738368 = (52097180607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082F01AtanPositive.lo) = q11EdgeS003G001082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667109779426 : Int) * 549755813888 = (833554889713 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082F01AtanPositive.hi) = q11EdgeS003G001082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082F01 : EV := ⟨⟨((14722338191 : Rat) / 8589934592), ((1884459288453 : Rat) / 1099511627776)⟩, ⟨((1493601478545 : Rat) / 1099511627776), ((746800739273 : Rat) / 549755813888)⟩, ⟨((52097180607 : Rat) / 34359738368), ((833554889713 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G001082F01AtU_exact : edge q11EdgeS003G001082F01U q11EdgeS003G001082Y = q11EdgeS003G001082F01 := by
  refine q11Edge082_exact q11EdgeS003G001082F01U q11EdgeS003G001082Y q11EdgeS003G001082F01LogArgument q11EdgeS003G001082F01AtanArgument q11EdgeS003G001082F01LogValue q11EdgeS003G001082F01AtanValue q11EdgeS003G001082F01
    q11EdgeS003G001082F01LogArgument_exact q11EdgeS003G001082F01AtanArgument_exact q11EdgeS003G001082F01LogValue_exact q11EdgeS003G001082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F01U = N3.frac (19590951015158668989661) (5043673888841805445000) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (5043673888841805445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043673888841805444999 rfl
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (19590951015158668989661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19590951015158668989661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082F01LogValue.lo = N3.frac (1493601478545) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082F01LogValue.hi = N3.frac (746800739273) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1493601478545 : Int) * (1099511627776 : Int) = (1493601478545 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) = N3.frac (1493601478545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746800739273 : Int) * (549755813888 : Int) = (746800739273 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) = N3.frac (746800739273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082F01AtanValue.lo = N3.frac (52097180607) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G001082F01AtanValue.hi = N3.frac (833554889713) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1493601478545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394089850769 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) - (1 : Rat)) = N3.frac (394089850769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19590951015158668989661 : Int) * (394089850769 : Int) * (5545578087491761588190650040320000 : Int) = (7720594961986668918992171493899309 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) - (1 : Rat))) = N3.frac (7720594961986668918992171493899309) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270780180053308671298371584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (52097180607 : Int) * (270780180053308671298371584 : Int) = (87109528600844861492109375 : Int) * 1008734777768361089 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.lo) = N3.frac (87109528600844861492109375) (270780180053308671298371584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270780180053308671298371584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7720594961986668918992171493899309 : Int) * 270780180053308671298371584 + (87109528600844861492109375 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (9504598107731971682350571493899309 : Int) * 5545578087491761588190650040320000 * 270780180053308671298371584 := rfl
  have hBridge57 : ((q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.lo)) = N3.frac (9504598107731971682350571493899309) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746800739273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197044925385 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) - (1 : Rat)) = N3.frac (197044925385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (554557808749176158819065004032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19590951015158668989661 : Int) * (197044925385 : Int) * (554557808749176158819065004032000 : Int) = (772059496200625987000733016288897 : Int) * 5043673888841805445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) - (1 : Rat))) = N3.frac (772059496200625987000733016288897) (554557808749176158819065004032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (833554889713 : Int) * (4332482880852938740773945344 : Int) = (1393752457615189842276640625 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.hi) = N3.frac (1393752457615189842276640625) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (554557808749176158819065004032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (554557808749176158819065004032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((772059496200625987000733016288897 : Int) * 4332482880852938740773945344 + (1393752457615189842276640625 : Int) * 554557808749176158819065004032000) * (554557808749176158819065004032000 : Int) = (950459810775370286812143016288897 : Int) * 554557808749176158819065004032000 * 4332482880852938740773945344 := rfl
  have hBridge77 : ((q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.hi)) = N3.frac (950459810775370286812143016288897) (554557808749176158819065004032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1884459288448 : Int) * 5545578087491761588190650040320000 ≤ (9504598107731971682350571493899309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1523864435403298393083581808246784 rfl
  have hInt80 : (9504598107731971682350571493899309 : Int) * 1099511627776 < ((1884459288448 : Int)+1) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4021713652088463195107068232073215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.lo))) = N3.frac (1884459288448) 1099511627776 := root129_rdn_cert (1884459288448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (554557808749176158819065004032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1884459288453 : Int)-1) * 554557808749176158819065004032000 < (950459810775370286812143016288897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323524352585571652638392107139071 rfl
  have hInt84 : (950459810775370286812143016288897 : Int) * 1099511627776 ≤ (1884459288453 : Int) * 554557808749176158819065004032000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231033456163604506180672896892928 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.hi))) = N3.frac (1884459288453) 1099511627776 := root129_rup_cert (1884459288453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082F01.g.lo = N3.frac (14722338191) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1884459288448 : Int) * 8589934592 = (14722338191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.lo))) = q11EdgeS003G001082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082F01.g.hi = N3.frac (1884459288453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1884459288453 : Int) * 1099511627776 = (1884459288453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F01AtanValue.hi))) = q11EdgeS003G001082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082F01.l.lo = N3.frac (1493601478545) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1493601478545 : Int) * 1099511627776 = (1493601478545 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.lo) = q11EdgeS003G001082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082F01.l.hi = N3.frac (746800739273) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746800739273 : Int) * 549755813888 = (746800739273 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F01LogValue.hi) = q11EdgeS003G001082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082F01.a.lo = N3.frac (52097180607) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52097180607 : Int) * 34359738368 = (52097180607 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G001082F01AtanValue.lo = q11EdgeS003G001082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082F01.a.hi = N3.frac (833554889713) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (833554889713 : Int) * 549755813888 = (833554889713 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G001082F01AtanValue.hi = q11EdgeS003G001082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082F01_exact : edge (q11EdgeS003G001082X + frequencyEdge 1) q11EdgeS003G001082Y = q11EdgeS003G001082F01 := by
  rw [q11EdgeS003G001082F01U_exact]
  exact q11EdgeS003G001082F01AtU_exact

end Li2Lean.P0.Q11Data
end
