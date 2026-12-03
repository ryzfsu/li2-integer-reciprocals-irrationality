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
def q11EdgeS003G001082F04U : Rat := ((34721972681684085324661 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082F04LogArgument : Rat := ((1206760538109992471340794987903698545774764921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082F04AtanArgument : Rat := ((34721972681684085324661 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082F04U_exact : q11EdgeS003G001082X + frequencyEdge 4 = q11EdgeS003G001082F04U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 2 + (9 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (34721972681684085324661 : Int) * 5043673888841805445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G001082X + frequencyEdge 4) = N3.frac (34721972681684085324661) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082F04U = N3.frac (34721972681684085324661) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34721972681684085324661 : Int) * 5043673888841805445000 = (34721972681684085324661 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X + frequencyEdge 4) = q11EdgeS003G001082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082F04LogArgument_exact : q11EdgeS003G001082F04U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082F04LogArgument := by
  have hBridge1 : q11EdgeS003G001082F04U = N3.frac (34721972681684085324661) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34721972681684085324661 : Int) * (34721972681684085324661 : Int) * (25438646296984620828154076727231648025000000 : Int) = (1205615386907615911670172487903698545774764921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082F04U * q11EdgeS003G001082F04U) = N3.frac (1205615386907615911670172487903698545774764921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04U ^ 2) = (q11EdgeS003G001082F04U * q11EdgeS003G001082F04U) := pow_two q11EdgeS003G001082F04U
  have hBridge8 : (q11EdgeS003G001082F04U ^ 2) = N3.frac (1205615386907615911670172487903698545774764921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1205615386907615911670172487903698545774764921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (1206760538109992471340794987903698545774764921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082F04U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (1206760538109992471340794987903698545774764921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082F04LogArgument = N3.frac (1206760538109992471340794987903698545774764921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206760538109992471340794987903698545774764921 : Int) * 25438646296984620828154076727231648025000000 = (1206760538109992471340794987903698545774764921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082F04U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082F04AtanArgument_exact : q11EdgeS003G001082F04U / q11EdgeS003G001082Y = q11EdgeS003G001082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G001082F04U = N3.frac (34721972681684085324661) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34721972681684085324661 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (34721972681684085324661 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082F04U / q11EdgeS003G001082Y) = N3.frac (34721972681684085324661) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082F04AtanArgument = N3.frac (34721972681684085324661) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34721972681684085324661 : Int) * 1070117377850000000000 = (34721972681684085324661 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082F04U / q11EdgeS003G001082Y) = q11EdgeS003G001082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082F04LogK : Int := 6
def q11EdgeS003G001082F04LogDown : Rat := ((814980008727 : Rat) / 1099511627776)
def q11EdgeS003G001082F04LogUp : Rat := ((101872501091 : Rat) / 137438953472)
def q11EdgeS003G001082F04LogY : Rat := ((-284531619049 : Rat) / 1914491636503)
theorem q11EdgeS003G001082F04LogK_exact : logRed q11EdgeS003G001082F04LogArgument = q11EdgeS003G001082F04LogK := by
  have hBridge1 : q11EdgeS003G001082F04LogArgument = N3.frac (1206760538109992471340794987903698545774764921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9550913628990283105548576312677738162113481 : Int) * 1206760538109992471340794987903698545774764921 + (-453077004798347858405913143059646489230732212 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082F04LogArgument.num = (1206760538109992471340794987903698545774764921 : Int) ∧ q11EdgeS003G001082F04LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (9550913628990283105548576312677738162113481) (-453077004798347858405913143059646489230732212) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1206760538109992471340794987903698545774764921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1206760538109992471340794987903698545774764921 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1206760538109992471340794987903698545774764921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (814036681503507866500930455271412736800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206760538109992471340794987903698545774764921 : Int) * 1 * (814036681503507866500930455271412736800000000 : Int) = (1206760538109992471340794987903698545774764921 : Int) * 25438646296984620828154076727231648025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082F04LogArgument / pow2z (5 : Int)) = N3.frac (1206760538109992471340794987903698545774764921) (814036681503507866500930455271412736800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (814036681503507866500930455271412736800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814036681503507866500930455271412736799999999 rfl
  have hInt41 : (4 : Int) * 814036681503507866500930455271412736800000000 < (1206760538109992471340794987903698545774764921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364134888315945948018663142625444690124294762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G001082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1206760538109992471340794987903698545774764921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G001082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G001082F04LogDown_exact : rdn (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK) = q11EdgeS003G001082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogArgument = N3.frac (1206760538109992471340794987903698545774764921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628073363007015733001860910542825473600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206760538109992471340794987903698545774764921 : Int) * 1 * (1628073363007015733001860910542825473600000000 : Int) = (1206760538109992471340794987903698545774764921 : Int) * 25438646296984620828154076727231648025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK) = N3.frac (1206760538109992471340794987903698545774764921) (1628073363007015733001860910542825473600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1628073363007015733001860910542825473600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814980008727 : Int) * 1628073363007015733001860910542825473600000000 ≤ (1206760538109992471340794987903698545774764921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505583650939619602465747213849917245254045696 rfl
  have hInt18 : (1206760538109992471340794987903698545774764921 : Int) * 1099511627776 < ((814980008727 : Int)+1) * 1628073363007015733001860910542825473600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122489712067396130536113696692908228345954303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK)) = N3.frac (814980008727) 1099511627776 := root129_rdn_cert (814980008727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F04LogDown = N3.frac (814980008727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814980008727 : Int) * 1099511627776 = (814980008727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK)) = q11EdgeS003G001082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F04LogUp_exact : rup (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK) = q11EdgeS003G001082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogArgument = N3.frac (1206760538109992471340794987903698545774764921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628073363007015733001860910542825473600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206760538109992471340794987903698545774764921 : Int) * 1 * (1628073363007015733001860910542825473600000000 : Int) = (1206760538109992471340794987903698545774764921 : Int) * 25438646296984620828154076727231648025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK) = N3.frac (1206760538109992471340794987903698545774764921) (1628073363007015733001860910542825473600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1628073363007015733001860910542825473600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814980008728 : Int)-1) * 1628073363007015733001860910542825473600000000 < (1206760538109992471340794987903698545774764921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1505583650939619602465747213849917245254045695 rfl
  have hInt18 : (1206760538109992471340794987903698545774764921 : Int) * 1099511627776 ≤ (814980008728 : Int) * 1628073363007015733001860910542825473600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122489712067396130536113696692908228345954304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK)) = N3.frac (814980008728) 1099511627776 := root129_rup_cert (814980008728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F04LogUp = N3.frac (101872501091) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814980008728 : Int) * 137438953472 = (101872501091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082F04LogArgument / pow2z q11EdgeS003G001082F04LogK)) = q11EdgeS003G001082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F04LogY_exact : logCoordinate q11EdgeS003G001082F04LogDown = q11EdgeS003G001082F04LogY := by
  have hBridge1 : q11EdgeS003G001082F04LogDown = N3.frac (814980008727) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((814980008727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284531619049 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082F04LogDown - (1 : Rat)) = N3.frac (-284531619049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((814980008727 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914491636503 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082F04LogDown + (1 : Rat)) = N3.frac (1914491636503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284531619049 : Int) * 1099511627776 * (1914491636503 : Int) = (-284531619049 : Int) * 1099511627776 * (1914491636503 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082F04LogDown - (1 : Rat)) / (q11EdgeS003G001082F04LogDown + (1 : Rat))) = N3.frac (-284531619049) (1914491636503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082F04LogDown = ((q11EdgeS003G001082F04LogDown - (1 : Rat)) / (q11EdgeS003G001082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082F04LogDown = N3.frac (-284531619049) (1914491636503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt23 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284531619049 : Int) * 1914491636503 = (-284531619049 : Int) * 1914491636503 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082F04LogDown = q11EdgeS003G001082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082F04LogH0 : Rat := ((2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412 : Rat) / 2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785)
def q11EdgeS003G001082F04LogH1 : Rat := ((211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827 : Rat) / 625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865)
def q11EdgeS003G001082F04LogH2 : Rat := ((34671324914610394266235893574997474957248209957014497173578101356250102303072 : Rat) / 170617698642386702120075121666902471526816317820275922818767440796907045180985)
def q11EdgeS003G001082F04LogH3 : Rat := ((1353253655182670573692863231834538676520998651303375 : Rat) / 9309945281693755364805926748517846348317501101762133)
def q11EdgeS003G001082F04LogH4 : Rat := ((41046684668787093239738708 : Rat) / 362862544397753573124831891)
def q11EdgeS003G001082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F04LogP1 : Rat := ((80958242238645259664401 : Rat) / 3665278226239935082069009)
def q11EdgeS003G001082F04LogP2 : Rat := ((6554236986371165425078389846373378891146688801 : Rat) / 13434264475748564739979692277803530084152238242081)
def q11EdgeS003G001082F04LogP3 : Rat := ((530619505632125099820097005134704950405397797953201506563795645073201 : Rat) / 49240317068509870741724421837489890772529961852893484218980502394489767729)
def q11EdgeS003G001082F04LogP4 : Rat := ((42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601 : Rat) / 180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561)
def q11EdgeS003G001082F04LogP5 : Rat := ((3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001 : Rat) / 661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049)
def q11EdgeS003G001082F04LogP6 : Rat := ((281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401 : Rat) / 2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441)
theorem q11EdgeS003G001082F04LogH6_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 6 0 = q11EdgeS003G001082F04LogH6 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082F04LogH5_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 5 1 = q11EdgeS003G001082F04LogH5 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80958242238645259664401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3665278226239935082069009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH6)) = q11EdgeS003G001082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 5 0 q11EdgeS003G001082F04LogH6 q11EdgeS003G001082F04LogH5 q11EdgeS003G001082F04LogH6_exact hBridge32
theorem q11EdgeS003G001082F04LogH4_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 4 2 = q11EdgeS003G001082F04LogH4 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH4 = N3.frac (41046684668787093239738708) (362862544397753573124831891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40318060488639285902759099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80958242238645259664401 : Int) * (1 : Int) * (40318060488639285902759099 : Int) = (80958242238645259664401 : Int) * 3665278226239935082069009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH5) = N3.frac (80958242238645259664401) (40318060488639285902759099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40318060488639285902759099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362862544397753573124831891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40318060488639285902759099 + (80958242238645259664401 : Int) * 9) * (362862544397753573124831891 : Int) = (41046684668787093239738708 : Int) * 9 * 40318060488639285902759099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH5)) = N3.frac (41046684668787093239738708) (362862544397753573124831891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362862544397753573124831891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362862544397753573124831891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41046684668787093239738708 : Int) * 362862544397753573124831891 = (41046684668787093239738708 : Int) * 362862544397753573124831891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH5)) = q11EdgeS003G001082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 4 1 q11EdgeS003G001082F04LogH5 q11EdgeS003G001082F04LogH4 q11EdgeS003G001082F04LogH5_exact hBridge32
theorem q11EdgeS003G001082F04LogH3_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 3 3 = q11EdgeS003G001082F04LogH3 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH3 = N3.frac (1353253655182670573692863231834538676520998651303375) (9309945281693755364805926748517846348317501101762133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F04LogH4 = N3.frac (41046684668787093239738708) (362862544397753573124831891) := rfl
  have hInt19 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362862544397753573124831891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1329992183099107909257989535502549478331071585966019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80958242238645259664401 : Int) * (41046684668787093239738708 : Int) * (1329992183099107909257989535502549478331071585966019 : Int) = (3323067440508952062124813761712742598561009333908 : Int) * 3665278226239935082069009 * 362862544397753573124831891 := rfl
  have hBridge23 : ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH4) = N3.frac (3323067440508952062124813761712742598561009333908) (1329992183099107909257989535502549478331071585966019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1329992183099107909257989535502549478331071585966019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9309945281693755364805926748517846348317501101762133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1329992183099107909257989535502549478331071585966019 + (3323067440508952062124813761712742598561009333908 : Int) * 7) * (9309945281693755364805926748517846348317501101762133 : Int) = (1353253655182670573692863231834538676520998651303375 : Int) * 7 * 1329992183099107909257989535502549478331071585966019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH4)) = N3.frac (1353253655182670573692863231834538676520998651303375) (9309945281693755364805926748517846348317501101762133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9309945281693755364805926748517846348317501101762133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9309945281693755364805926748517846348317501101762133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1353253655182670573692863231834538676520998651303375 : Int) * 9309945281693755364805926748517846348317501101762133 = (1353253655182670573692863231834538676520998651303375 : Int) * 9309945281693755364805926748517846348317501101762133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH4)) = q11EdgeS003G001082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 3 2 q11EdgeS003G001082F04LogH4 q11EdgeS003G001082F04LogH3 q11EdgeS003G001082F04LogH4_exact hBridge32
theorem q11EdgeS003G001082F04LogH2_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 2 4 = q11EdgeS003G001082F04LogH2 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH2 = N3.frac (34671324914610394266235893574997474957248209957014497173578101356250102303072) (170617698642386702120075121666902471526816317820275922818767440796907045180985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F04LogH3 = N3.frac (1353253655182670573692863231834538676520998651303375) (9309945281693755364805926748517846348317501101762133) := rfl
  have hInt19 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9309945281693755364805926748517846348317501101762133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34123539728477340424015024333380494305363263564055184563753488159381409036197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80958242238645259664401 : Int) * (1353253655182670573692863231834538676520998651303375 : Int) * (34123539728477340424015024333380494305363263564055184563753488159381409036197 : Int) = (109557037226610768444173848323396130376989278591862521964922639373738653375 : Int) * 3665278226239935082069009 * 9309945281693755364805926748517846348317501101762133 := rfl
  have hBridge23 : ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH3) = N3.frac (109557037226610768444173848323396130376989278591862521964922639373738653375) (34123539728477340424015024333380494305363263564055184563753488159381409036197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34123539728477340424015024333380494305363263564055184563753488159381409036197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170617698642386702120075121666902471526816317820275922818767440796907045180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34123539728477340424015024333380494305363263564055184563753488159381409036197 + (109557037226610768444173848323396130376989278591862521964922639373738653375 : Int) * 5) * (170617698642386702120075121666902471526816317820275922818767440796907045180985 : Int) = (34671324914610394266235893574997474957248209957014497173578101356250102303072 : Int) * 5 * 34123539728477340424015024333380494305363263564055184563753488159381409036197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH3)) = N3.frac (34671324914610394266235893574997474957248209957014497173578101356250102303072) (170617698642386702120075121666902471526816317820275922818767440796907045180985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170617698642386702120075121666902471526816317820275922818767440796907045180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170617698642386702120075121666902471526816317820275922818767440796907045180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34671324914610394266235893574997474957248209957014497173578101356250102303072 : Int) * 170617698642386702120075121666902471526816317820275922818767440796907045180985 = (34671324914610394266235893574997474957248209957014497173578101356250102303072 : Int) * 170617698642386702120075121666902471526816317820275922818767440796907045180985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH3)) = q11EdgeS003G001082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 2 3 q11EdgeS003G001082F04LogH3 q11EdgeS003G001082F04LogH2 q11EdgeS003G001082F04LogH3_exact hBridge32
theorem q11EdgeS003G001082F04LogH1_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 1 5 = q11EdgeS003G001082F04LogH1 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH1 = N3.frac (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827) (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F04LogH2 = N3.frac (34671324914610394266235893574997474957248209957014497173578101356250102303072) (170617698642386702120075121666902471526816317820275922818767440796907045180985) := rfl
  have hInt19 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170617698642386702120075121666902471526816317820275922818767440796907045180985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80958242238645259664401 : Int) * (34671324914610394266235893574997474957248209957014497173578101356250102303072 : Int) * (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) = (2806929521171804971877351269480931065160942498407199611235623423893526886289881371511038155911339872 : Int) * 3665278226239935082069009 * 170617698642386702120075121666902471526816317820275922818767440796907045180985 := rfl
  have hBridge23 : ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH2) = N3.frac (2806929521171804971877351269480931065160942498407199611235623423893526886289881371511038155911339872) (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 + (2806929521171804971877351269480931065160942498407199611235623423893526886289881371511038155911339872 : Int) * 3) * (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) = (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827 : Int) * 3 * 625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH2)) = N3.frac (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827) (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827 : Int) * 625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 = (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827 : Int) * 625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH2)) = q11EdgeS003G001082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 1 4 q11EdgeS003G001082F04LogH2 q11EdgeS003G001082F04LogH1 q11EdgeS003G001082F04LogH2_exact hBridge32
theorem q11EdgeS003G001082F04LogH0_exact : hsum (q11EdgeS003G001082F04LogY ^ 2) 0 6 = q11EdgeS003G001082F04LogH0 := by
  have hBridge1 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt2 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge6 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge8 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F04LogH0 = N3.frac (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412) (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F04LogH1 = N3.frac (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827) (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865) := rfl
  have hInt19 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80958242238645259664401 : Int) * (211260708136207442131492644517647836346073379188758443708710582420978039903689517800324737854799537827 : Int) * (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) = (17103295584798817612332835387681641772796646867889305090987136733290942287614723712150548526930248510405716387271379924796627 : Int) * 3665278226239935082069009 * 625361335845106911478845879744500715842737310071053732292424876991253539052198909286441099096664593865 := rfl
  have hBridge23 : ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH1) = N3.frac (17103295584798817612332835387681641772796646867889305090987136733290942287614723712150548526930248510405716387271379924796627) (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 + (17103295584798817612332835387681641772796646867889305090987136733290942287614723712150548526930248510405716387271379924796627 : Int) * 1) * (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) = (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412 : Int) * 1 * 2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH1)) = N3.frac (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412) (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412 : Int) * 2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 = (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412 : Int) * 2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F04LogY ^ 2) * q11EdgeS003G001082F04LogH1)) = q11EdgeS003G001082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 0 5 q11EdgeS003G001082F04LogH1 q11EdgeS003G001082F04LogH0 q11EdgeS003G001082F04LogH1_exact hBridge32
theorem q11EdgeS003G001082F04LogP0_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F04LogP0 := by
  have hBridge1 : q11EdgeS003G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082F04LogP1_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F04LogP1 := by
  have hBridge1 : q11EdgeS003G001082F04LogP1 = N3.frac (80958242238645259664401) (3665278226239935082069009) := rfl
  have hBridge2 : q11EdgeS003G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt4 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge8 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge10 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80958242238645259664401 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1 * 3665278226239935082069009 := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogP0 * (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80958242238645259664401 : Int) * 3665278226239935082069009 = (80958242238645259664401 : Int) * 3665278226239935082069009 := rfl
  have hBridge19 : (q11EdgeS003G001082F04LogP0 * (q11EdgeS003G001082F04LogY ^ 2)) = q11EdgeS003G001082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 0 q11EdgeS003G001082F04LogP0 q11EdgeS003G001082F04LogP1 q11EdgeS003G001082F04LogP0_exact hBridge19
theorem q11EdgeS003G001082F04LogP2_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F04LogP2 := by
  have hBridge1 : q11EdgeS003G001082F04LogP2 = N3.frac (6554236986371165425078389846373378891146688801) (13434264475748564739979692277803530084152238242081) := rfl
  have hBridge2 : q11EdgeS003G001082F04LogP1 = N3.frac (80958242238645259664401) (3665278226239935082069009) := rfl
  have hBridge3 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt4 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge8 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge10 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge9.trans hBridge8
  have hInt11 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13434264475748564739979692277803530084152238242081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80958242238645259664401 : Int) * (80958242238645259664401 : Int) * (13434264475748564739979692277803530084152238242081 : Int) = (6554236986371165425078389846373378891146688801 : Int) * 3665278226239935082069009 * 3665278226239935082069009 := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogP1 * (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (6554236986371165425078389846373378891146688801) (13434264475748564739979692277803530084152238242081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13434264475748564739979692277803530084152238242081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13434264475748564739979692277803530084152238242081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6554236986371165425078389846373378891146688801 : Int) * 13434264475748564739979692277803530084152238242081 = (6554236986371165425078389846373378891146688801 : Int) * 13434264475748564739979692277803530084152238242081 := rfl
  have hBridge19 : (q11EdgeS003G001082F04LogP1 * (q11EdgeS003G001082F04LogY ^ 2)) = q11EdgeS003G001082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 1 q11EdgeS003G001082F04LogP1 q11EdgeS003G001082F04LogP2 q11EdgeS003G001082F04LogP1_exact hBridge19
theorem q11EdgeS003G001082F04LogP3_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F04LogP3 := by
  have hBridge1 : q11EdgeS003G001082F04LogP3 = N3.frac (530619505632125099820097005134704950405397797953201506563795645073201) (49240317068509870741724421837489890772529961852893484218980502394489767729) := rfl
  have hBridge2 : q11EdgeS003G001082F04LogP2 = N3.frac (6554236986371165425078389846373378891146688801) (13434264475748564739979692277803530084152238242081) := rfl
  have hBridge3 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt4 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge8 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge10 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge9.trans hBridge8
  have hInt11 : (13434264475748564739979692277803530084152238242081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49240317068509870741724421837489890772529961852893484218980502394489767729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6554236986371165425078389846373378891146688801 : Int) * (80958242238645259664401 : Int) * (49240317068509870741724421837489890772529961852893484218980502394489767729 : Int) = (530619505632125099820097005134704950405397797953201506563795645073201 : Int) * 13434264475748564739979692277803530084152238242081 * 3665278226239935082069009 := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogP2 * (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (530619505632125099820097005134704950405397797953201506563795645073201) (49240317068509870741724421837489890772529961852893484218980502394489767729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49240317068509870741724421837489890772529961852893484218980502394489767729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49240317068509870741724421837489890772529961852893484218980502394489767729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (530619505632125099820097005134704950405397797953201506563795645073201 : Int) * 49240317068509870741724421837489890772529961852893484218980502394489767729 = (530619505632125099820097005134704950405397797953201506563795645073201 : Int) * 49240317068509870741724421837489890772529961852893484218980502394489767729 := rfl
  have hBridge19 : (q11EdgeS003G001082F04LogP2 * (q11EdgeS003G001082F04LogY ^ 2)) = q11EdgeS003G001082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 2 q11EdgeS003G001082F04LogP2 q11EdgeS003G001082F04LogP3 q11EdgeS003G001082F04LogP2_exact hBridge19
theorem q11EdgeS003G001082F04LogP4_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F04LogP4 := by
  have hBridge1 : q11EdgeS003G001082F04LogP4 = N3.frac (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601) (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561) := rfl
  have hBridge2 : q11EdgeS003G001082F04LogP3 = N3.frac (530619505632125099820097005134704950405397797953201506563795645073201) (49240317068509870741724421837489890772529961852893484218980502394489767729) := rfl
  have hBridge3 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt4 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge8 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge10 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge9.trans hBridge8
  have hInt11 : (49240317068509870741724421837489890772529961852893484218980502394489767729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (530619505632125099820097005134704950405397797953201506563795645073201 : Int) * (80958242238645259664401 : Int) * (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 : Int) = (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601 : Int) * 49240317068509870741724421837489890772529961852893484218980502394489767729 * 3665278226239935082069009 := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogP3 * (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601) (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601 : Int) * 180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 = (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601 : Int) * 180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 := rfl
  have hBridge19 : (q11EdgeS003G001082F04LogP3 * (q11EdgeS003G001082F04LogY ^ 2)) = q11EdgeS003G001082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 3 q11EdgeS003G001082F04LogP3 q11EdgeS003G001082F04LogP4 q11EdgeS003G001082F04LogP3_exact hBridge19
theorem q11EdgeS003G001082F04LogP5_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F04LogP5 := by
  have hBridge1 : q11EdgeS003G001082F04LogP5 = N3.frac (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001) (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049) := rfl
  have hBridge2 : q11EdgeS003G001082F04LogP4 = N3.frac (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601) (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561) := rfl
  have hBridge3 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt4 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge8 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge10 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge9.trans hBridge8
  have hInt11 : (180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42958022473515776510084153133628137614586456119543808488024502043394560176700516986338817601 : Int) * (80958242238645259664401 : Int) * (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 : Int) = (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001 : Int) * 180479462004359859012653933548196454788668776355282462422056241555917327287791893011959913159210561 * 3665278226239935082069009 := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogP4 * (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001) (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001 : Int) * 661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 = (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001 : Int) * 661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 := rfl
  have hBridge19 : (q11EdgeS003G001082F04LogP4 * (q11EdgeS003G001082F04LogY ^ 2)) = q11EdgeS003G001082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 4 q11EdgeS003G001082F04LogP4 q11EdgeS003G001082F04LogP5 q11EdgeS003G001082F04LogP4_exact hBridge19
theorem q11EdgeS003G001082F04LogP6_exact : (q11EdgeS003G001082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F04LogP6 := by
  have hBridge1 : q11EdgeS003G001082F04LogP6 = N3.frac (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401) (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441) := rfl
  have hBridge2 : q11EdgeS003G001082F04LogP5 = N3.frac (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001) (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049) := rfl
  have hBridge3 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hInt4 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge8 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge10 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge9.trans hBridge8
  have hInt11 : (661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3477805989504057253382654525018829368457762981304703834984664909110662896012774450398298506934344216384900411922001 : Int) * (80958242238645259664401 : Int) * (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 : Int) = (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401 : Int) * 661507442368077862835296995430623817401414400133136474269381566664199811539673771757607711574868400071975192656004963604049 * 3665278226239935082069009 := rfl
  have hBridge15 : (q11EdgeS003G001082F04LogP5 * (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401) (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401 : Int) * 2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 = (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401 : Int) * 2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 := rfl
  have hBridge19 : (q11EdgeS003G001082F04LogP5 * (q11EdgeS003G001082F04LogY ^ 2)) = q11EdgeS003G001082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04LogY ^ 2) 5 q11EdgeS003G001082F04LogP5 q11EdgeS003G001082F04LogP6 q11EdgeS003G001082F04LogP5_exact hBridge19
def q11EdgeS003G001082F04LogPositive : QI := ⟨((2121741486851 : Rat) / 549755813888), ((2121741486891 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082F04LogPositive_exact : logPos q11EdgeS003G001082F04LogArgument q11EdgeS003G001082F04LogK = q11EdgeS003G001082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082F04LogArgument q11EdgeS003G001082F04LogK q11EdgeS003G001082F04LogDown q11EdgeS003G001082F04LogUp q11EdgeS003G001082F04LogY q11EdgeS003G001082F04LogH0 q11EdgeS003G001082F04LogP6 q11EdgeS003G001082F04LogPositive
    q11EdgeS003G001082F04LogDown_exact q11EdgeS003G001082F04LogUp_exact q11EdgeS003G001082F04LogY_exact q11EdgeS003G001082F04LogH0_exact q11EdgeS003G001082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04LogDown = N3.frac (814980008727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082F04LogUp = N3.frac (101872501091) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G001082F04LogY = N3.frac (-284531619049) (1914491636503) := rfl
  have hBridge7 : q11EdgeS003G001082F04LogH0 = N3.frac (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412) (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785) := rfl
  have hBridge8 : q11EdgeS003G001082F04LogP6 = N3.frac (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401) (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (814980008727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814980008726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914491636503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914491636502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284531619049 : Int) * 1 < (0 : Int) * 1914491636503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284531619048 rfl
  have hBridge16 : q11EdgeS003G001082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082F04LogY) = N3.frac (284531619049) (1914491636503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284531619049) (1914491636503))
  have hInt18 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284531619049 : Int) * (2309226583390188612336636924554793169068697543329207188434394265224743289272584342852261269133849254759799758940328578812826412 : Int) * (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) = (-657047978523000977169625919163251363908442099509148150934807427801996925952126176560161609517409658346307895010331603109658697334149522188 : Int) * 1914491636503 * 2292123287805389794724304089167111527295900896461317883343407128491452346984969619140110720606919006249394042553057198888029785 := rfl
  have hBridge22 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0) = N3.frac (-657047978523000977169625919163251363908442099509148150934807427801996925952126176560161609517409658346307895010331603109658697334149522188) (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-657047978523000977169625919163251363908442099509148150934807427801996925952126176560161609517409658346307895010331603109658697334149522188 : Int) * (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) = (-1314095957046001954339251838326502727816884199018296301869614855603993851904252353120323219034819316692615790020663206219317394668299044376 : Int) * 1 * 4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) = N3.frac (-1314095957046001954339251838326502727816884199018296301869614855603993851904252353120323219034819316692615790020663206219317394668299044376) (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4641893317268003522751999586257875187226341826329264677090239753166011232764111461535092157688941488094621043751240785379408962852227360201830569794467441648823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284531619049 : Int) * (281557059757280840528813065655686801003640305808552217277795955160724202446394985805454611710297275147128930514292876284918835024648386401 : Int) * (4641893317268003522751999586257875187226341826329264677090239753166011232764111461535092157688941488094621043751240785379408962852227360201830569794467441648823 : Int) = (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * 1914491636503 * 2424608825007384510596673704887237393847805463707869930252952631989861594189388811546539232559505553315036655732758368418294569941816758880369817441 := rfl
  have hBridge32 : ((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) = N3.frac (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649) (4641893317268003522751999586257875187226341826329264677090239753166011232764111461535092157688941488094621043751240785379408962852227360201830569794467441648823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914491636503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284531619049 : Int) * (-284531619049 : Int) * (3665278226239935082069009 : Int) = (80958242238645259664401 : Int) * 1914491636503 * 1914491636503 := rfl
  have hBridge37 : (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) = N3.frac (80958242238645259664401) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082F04LogY ^ 2) = (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogY) := pow_two q11EdgeS003G001082F04LogY
  have hBridge39 : (q11EdgeS003G001082F04LogY ^ 2) = N3.frac (80958242238645259664401) (3665278226239935082069009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3665278226239935082069009 - (80958242238645259664401 : Int) * 1) * (3665278226239935082069009 : Int) = (3584319984001289822404608 : Int) * 1 * 3665278226239935082069009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2)) = N3.frac (3584319984001289822404608) (3665278226239935082069009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4641893317268003522751999586257875187226341826329264677090239753166011232764111461535092157688941488094621043751240785379408962852227360201830569794467441648823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3665278226239935082069009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4539363713666573895501905163240942889731933791156121375562697275323961994351933956737611050509445878868312051557020932086645615655511122282112561178562711781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3584319984001289822404608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * 3665278226239935082069009 * (4539363713666573895501905163240942889731933791156121375562697275323961994351933956737611050509445878868312051557020932086645615655511122282112561178562711781376 : Int) = (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * 4641893317268003522751999586257875187226341826329264677090239753166011232764111461535092157688941488094621043751240785379408962852227360201830569794467441648823 * (3584319984001289822404608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))) = N3.frac (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649) (4539363713666573895501905163240942889731933791156121375562697275323961994351933956737611050509445878868312051557020932086645615655511122282112561178562711781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4539363713666573895501905163240942889731933791156121375562697275323961994351933956737611050509445878868312051557020932086645615655511122282112561178562711781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * (2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 : Int) = (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * 1 * 4539363713666573895501905163240942889731933791156121375562697275323961994351933956737611050509445878868312051557020932086645615655511122282112561178562711781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2)))) = N3.frac (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649) (2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G001082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G001082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((101872501091 : Int) * 1099511627776 - (814980008727 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G001082F04LogUp - q11EdgeS003G001082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814980008727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (814980008727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (814980008727 : Int) = (1 : Int) * 1099511627776 * (814980008727 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082F04LogUp - q11EdgeS003G001082F04LogDown) / q11EdgeS003G001082F04LogDown) = N3.frac (1) (814980008727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (291275838293605158294705581307960502091132418265851121598606408499954227970915762223996709074356110560716689974908843142226427004561963679768889342291107339304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1314095957046001954339251838326502727816884199018296301869614855603993851904252353120323219034819316692615790020663206219317394668299044376 : Int) * 2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 - (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * 4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855) * (291275838293605158294705581307960502091132418265851121598606408499954227970915762223996709074356110560716689974908843142226427004561963679768889342291107339304960 : Int) = (-87224822227601124686956030878838761566371392186019323592766762579329917549949886995942124153917464595081848913461039934069051521950501158904809265259184036976707 : Int) * 4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 * 2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) = N3.frac (-87224822227601124686956030878838761566371392186019323592766762579329917549949886995942124153917464595081848913461039934069051521950501158904809265259184036976707) (291275838293605158294705581307960502091132418265851121598606408499954227970915762223996709074356110560716689974908843142226427004561963679768889342291107339304960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (291275838293605158294705581307960502091132418265851121598606408499954227970915762223996709074356110560716689974908843142226427004561963679768889342291107339304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27778228597031131581755216723247575959313623262963401946888581132884428784457756254577322871623621994086903569689640344832079601722904556252373632649527296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-87224822227601124686956030878838761566371392186019323592766762579329917549949886995942124153917464595081848913461039934069051521950501158904809265259184036976707 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 291275838293605158294705581307960502091132418265851121598606408499954227970915762223996709074356110560716689974908843142226427004561963679768889342291107339304960) * (27778228597031131581755216723247575959313623262963401946888581132884428784457756254577322871623621994086903569689640344832079601722904556252373632649527296000000000000000000000 : Int) = (107207997726734225915877289841360046832958279574500537175125960769751247828845045346432843639684109636370896303614042506424792682079153408481926180848261889061000484547124156717 : Int) * 291275838293605158294705581307960502091132418265851121598606408499954227970915762223996709074356110560716689974908843142226427004561963679768889342291107339304960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogK : Rat) * L2.lo)) = N3.frac (107207997726734225915877289841360046832958279574500537175125960769751247828845045346432843639684109636370896303614042506424792682079153408481926180848261889061000484547124156717) (27778228597031131581755216723247575959313623262963401946888581132884428784457756254577322871623621994086903569689640344832079601722904556252373632649527296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1314095957046001954339251838326502727816884199018296301869614855603993851904252353120323219034819316692615790020663206219317394668299044376 : Int) * 2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 + (80111886067415160521450758905277702263625254354540841412710114520144264337432011944581374005414518642705624283179572324715012351118133204621884152649 : Int) * 4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855) * (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 : Int) = (-261674466621117221788958419034999200342050345815066524925303839850202964469338577448003723264424735801076367385499789104158883875820943966353465228218701313390391 : Int) * 4388250864337177571485548171377358182138245061589933236118219558561396601426494684091287205143354973659176884679501296904909294942057241855 * 2269681856833286947750952581620471444865966895578060687781348637661980997175966978368805525254722939434156025778510466043322807827755561141056280589281355890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) = N3.frac (-261674466621117221788958419034999200342050345815066524925303839850202964469338577448003723264424735801076367385499789104158883875820943966353465228218701313390391) (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814980008727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-261674466621117221788958419034999200342050345815066524925303839850202964469338577448003723264424735801076367385499789104158883875820943966353465228218701313390391 : Int) * 814980008727 + (1 : Int) * 873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880) * (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 : Int) = (-261674466620045014488750239244124170637079061524667988455096564101967518482137510484876976719153842004119413637384725286489045852038761768671826596753332431664951 : Int) * 873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 * 814980008727 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogUp - q11EdgeS003G001082F04LogDown) / q11EdgeS003G001082F04LogDown)) = N3.frac (-261674466620045014488750239244124170637079061524667988455096564101967518482137510484876976719153842004119413637384725286489045852038761768671826596753332431664951) (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83334685791093394745265650169742727877940869788890205840665743398653286353373268763731968614870865982260710709068921034496238805168713668757120897948581888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-261674466620045014488750239244124170637079061524667988455096564101967518482137510484876976719153842004119413637384725286489045852038761768671826596753332431664951 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880) * (83334685791093394745265650169742727877940869788890205840665743398653286353373268763731968614870865982260710709068921034496238805168713668757120897948581888000000000000000000000 : Int) = (321623993186187781314503590646981771559602894248035195296210335766590889707361005204332688848098486316983751558312297016364813945338822538201618546999048879911598141736583492729 : Int) * 873827514880815474884116743923881506273397254797553364795819225499862683912747286671990127223068331682150069924726529426679281013685891039306668026873322017914880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogUp - q11EdgeS003G001082F04LogDown) / q11EdgeS003G001082F04LogDown)) + ((q11EdgeS003G001082F04LogK : Rat) * L2.hi)) = N3.frac (321623993186187781314503590646981771559602894248035195296210335766590889707361005204332688848098486316983751558312297016364813945338822538201618546999048879911598141736583492729) (83334685791093394745265650169742727877940869788890205840665743398653286353373268763731968614870865982260710709068921034496238805168713668757120897948581888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27778228597031131581755216723247575959313623262963401946888581132884428784457756254577322871623621994086903569689640344832079601722904556252373632649527296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243482973702 : Int) * 27778228597031131581755216723247575959313623262963401946888581132884428784457756254577322871623621994086903569689640344832079601722904556252373632649527296000000000000000000000 ≤ (107207997726734225915877289841360046832958279574500537175125960769751247828845045346432843639684109636370896303614042506424792682079153408481926180848261889061000484547124156717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23654676080889407127029916406252133695517077232093371545204563938156944156441936965978364351547027938863384179872883832295999265434100708751138907106201131533215731479994171392 rfl
  have hInt115 : (107207997726734225915877289841360046832958279574500537175125960769751247828845045346432843639684109636370896303614042506424792682079153408481926180848261889061000484547124156717 : Int) * 1099511627776 < ((4243482973702 : Int)+1) * 27778228597031131581755216723247575959313623262963401946888581132884428784457756254577322871623621994086903569689640344832079601722904556252373632649527296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4123552516141724454725300316995442263796546030870030401684017194727484628015819288598958520076594055223519389816756512536080336288803847501234725543326164466784268520005828607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogK : Rat) * L2.lo))) = N3.frac (4243482973702) 1099511627776 := root129_rdn_cert (4243482973702 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83334685791093394745265650169742727877940869788890205840665743398653286353373268763731968614870865982260710709068921034496238805168713668757120897948581888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243482973782 : Int)-1) * 83334685791093394745265650169742727877940869788890205840665743398653286353373268763731968614870865982260710709068921034496238805168713668757120897948581888000000000000000000000 < (321623993186187781314503590646981771559602894248035195296210335766590889707361005204332688848098486316983751558312297016364813945338822538201618546999048879911598141736583492729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68214815965359796529398305715586736180452713420800904667544575011639367249550545770107215046075517464792118671702361074010104305287574042166901353355341274367679499394250440703 rfl
  have hInt119 : (321623993186187781314503590646981771559602894248035195296210335766590889707361005204332688848098486316983751558312297016364813945338822538201618546999048879911598141736583492729 : Int) * 1099511627776 ≤ (4243482973782 : Int) * 83334685791093394745265650169742727877940869788890205840665743398653286353373268763731968614870865982260710709068921034496238805168713668757120897948581888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15119869825733598215867344454155991697488156368089301173121168387013919103822722993624753568795348517468592037366559960486134499881139626590219544593240613632320500605749559296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogUp - q11EdgeS003G001082F04LogDown) / q11EdgeS003G001082F04LogDown)) + ((q11EdgeS003G001082F04LogK : Rat) * L2.hi))) = N3.frac (4243482973782) 1099511627776 := root129_rup_cert (4243482973782 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082F04LogPositive.lo = N3.frac (2121741486851) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G001082F04LogPositive.hi = N3.frac (2121741486891) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243482973702 : Int) * 549755813888 = (2121741486851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogK : Rat) * L2.lo))) = q11EdgeS003G001082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243482973782 : Int) * 549755813888 = (2121741486891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082F04LogY * q11EdgeS003G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082F04LogY) * q11EdgeS003G001082F04LogP6) / ((1 : Rat) - (q11EdgeS003G001082F04LogY ^ 2))))) + ((q11EdgeS003G001082F04LogUp - q11EdgeS003G001082F04LogDown) / q11EdgeS003G001082F04LogDown)) + ((q11EdgeS003G001082F04LogK : Rat) * L2.hi))) = q11EdgeS003G001082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082F04LogValue : QI := ⟨((2121741486851 : Rat) / 549755813888), ((2121741486891 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082F04LogValue_exact : logI q11EdgeS003G001082F04LogArgument = q11EdgeS003G001082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082F04LogArgument q11EdgeS003G001082F04LogK q11EdgeS003G001082F04LogPositive q11EdgeS003G001082F04LogValue q11EdgeS003G001082F04LogK_exact q11EdgeS003G001082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04LogArgument = N3.frac (1206760538109992471340794987903698545774764921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (1206760538109992471340794987903698545774764921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206760538109992471340794987903698545774764920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F04LogPositive.lo = N3.frac (2121741486851) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G001082F04LogPositive.hi = N3.frac (2121741486891) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G001082F04LogValue.lo = N3.frac (2121741486851) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G001082F04LogValue.hi = N3.frac (2121741486891) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2121741486851 : Int) * 549755813888 = (2121741486851 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G001082F04LogPositive.lo = q11EdgeS003G001082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2121741486891 : Int) * 549755813888 = (2121741486891 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G001082F04LogPositive.hi = q11EdgeS003G001082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082F04AtanMagnitude : Rat := ((34721972681684085324661 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082F04AtanReduced : Rat := ((1070117377850000000000 : Rat) / 34721972681684085324661)
def q11EdgeS003G001082F04AtanRatio : Rat := ((1070117377850000000000 : Rat) / 34721972681684085324661)
def q11EdgeS003G001082F04AtanDown : Rat := ((33886510735 : Rat) / 1099511627776)
def q11EdgeS003G001082F04AtanUp : Rat := ((2117906921 : Rat) / 68719476736)
def q11EdgeS003G001082F04AtanIndex : Nat := 0
theorem q11EdgeS003G001082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082F04AtanArgument = q11EdgeS003G001082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082F04AtanArgument = N3.frac (34721972681684085324661) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (34721972681684085324661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34721972681684085324661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082F04AtanMagnitude = N3.frac (34721972681684085324661) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34721972681684085324661 : Int) * 1070117377850000000000 = (34721972681684085324661 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082F04AtanArgument = q11EdgeS003G001082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082F04AtanMagnitude = q11EdgeS003G001082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G001082F04AtanMagnitude = N3.frac (34721972681684085324661) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (34721972681684085324661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33651855303834085324660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (34721972681684085324661 : Int) = (1070117377850000000000 : Int) * 1 * (34721972681684085324661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082F04AtanMagnitude) = N3.frac (1070117377850000000000) (34721972681684085324661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082F04AtanReduced = N3.frac (1070117377850000000000) (34721972681684085324661) := rfl
  have hInt14 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 34721972681684085324661 = (1070117377850000000000 : Int) * 34721972681684085324661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082F04AtanMagnitude) = q11EdgeS003G001082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082F04AtanIndex_exact : atIdx q11EdgeS003G001082F04AtanReduced = q11EdgeS003G001082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G001082F04AtanReduced = N3.frac (1070117377850000000000) (34721972681684085324661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34721972681684085324661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34721972681684085324660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 34721972681684085324661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26161033658884085324660 rfl
  have hBridge13 : q11EdgeS003G001082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082F04AtanIndex]
theorem q11EdgeS003G001082F04AtanRatio_exact : (q11EdgeS003G001082F04AtanReduced - (q11EdgeS003G001082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082F04AtanReduced * ((q11EdgeS003G001082F04AtanIndex : Rat) / 4)) = q11EdgeS003G001082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G001082F04AtanReduced = N3.frac (1070117377850000000000) (34721972681684085324661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 34721972681684085324661) * (34721972681684085324661 : Int) = (1070117377850000000000 : Int) * 34721972681684085324661 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082F04AtanReduced - ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (34721972681684085324661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34721972681684085324661 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082F04AtanReduced * ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082F04AtanReduced * ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (34721972681684085324661 : Int) = (1070117377850000000000 : Int) * 34721972681684085324661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F04AtanReduced - ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F04AtanReduced * ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (34721972681684085324661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082F04AtanRatio = N3.frac (1070117377850000000000) (34721972681684085324661) := rfl
  have hInt35 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34721972681684085324661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 34721972681684085324661 = (1070117377850000000000 : Int) * 34721972681684085324661 := rfl
  have hBridge38 : ((q11EdgeS003G001082F04AtanReduced - ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F04AtanReduced * ((q11EdgeS003G001082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082F04AtanDown_exact : rdn q11EdgeS003G001082F04AtanRatio = q11EdgeS003G001082F04AtanDown := by
  have hBridge1 : q11EdgeS003G001082F04AtanRatio = N3.frac (1070117377850000000000) (34721972681684085324661) := rfl
  have hInt2 : 0 < (34721972681684085324661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33886510735 : Int) * 34721972681684085324661 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12973851928819063264165 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((33886510735 : Int)+1) * 34721972681684085324661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21748120752865022060495 rfl
  have hBridge5 : (rdn q11EdgeS003G001082F04AtanRatio) = N3.frac (33886510735) 1099511627776 := root129_rdn_cert (33886510735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33886510735 : Int) * 1099511627776 = (33886510735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082F04AtanRatio) = q11EdgeS003G001082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082F04AtanUp_exact : rup q11EdgeS003G001082F04AtanRatio = q11EdgeS003G001082F04AtanUp := by
  have hBridge1 : q11EdgeS003G001082F04AtanRatio = N3.frac (1070117377850000000000) (34721972681684085324661) := rfl
  have hInt2 : 0 < (34721972681684085324661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33886510736 : Int)-1) * 34721972681684085324661 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12973851928819063264164 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (33886510736 : Int) * 34721972681684085324661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21748120752865022060496 rfl
  have hBridge5 : (rup q11EdgeS003G001082F04AtanRatio) = N3.frac (33886510736) 1099511627776 := root129_rup_cert (33886510736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F04AtanUp = N3.frac (2117906921) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33886510736 : Int) * 68719476736 = (2117906921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082F04AtanRatio) = q11EdgeS003G001082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082F04AtanH0 : Rat := ((23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709 : Rat) / (9 * 2 ^ 400))
def q11EdgeS003G001082F04AtanH1 : Rat := ((6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323 : Rat) / (9 * 2 ^ 320))
def q11EdgeS003G001082F04AtanH2 : Rat := ((15890842887709130030594750424785777000917531118549631301298623670044367609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS003G001082F04AtanH3 : Rat := ((13143804858382873672921978714229196368401861087709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G001082F04AtanH4 : Rat := ((1207986305024798317236901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G001082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F04AtanP1 : Rat := ((1148295609793270240225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082F04AtanP2 : Rat := ((1318582807470498348830763018076629208050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082F04AtanP3 : Rat := ((1514122848967258151442792607554426172345373806534195797711390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082F04AtanP4 : Rat := ((1738660620156781316201634032907021324358423773005274474035046279098965971312562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082F04AtanP5 : Rat := ((1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082F04AtanP6 : Rat := ((2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082F04AtanH6_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 6 0 = q11EdgeS003G001082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082F04AtanH5_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 5 1 = q11EdgeS003G001082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1148295609793270240225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH6)) = q11EdgeS003G001082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F04AtanDown ^ 2) 5 0 q11EdgeS003G001082F04AtanH6 q11EdgeS003G001082F04AtanH5 q11EdgeS003G001082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d123c8ec3d725ae : q11EdgeS003G001082F04AtanH4 = N3.frac (1207986305024798317236901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanH4_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 4 2 = q11EdgeS003G001082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH4 = N3.frac (1207986305024798317236901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d123c8ec3d725ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1148295609793270240225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-104390509981206385475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH5) = N3.frac (-104390509981206385475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-104390509981206385475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207986305024798317236901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH5)) = N3.frac (1207986305024798317236901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207986305024798317236901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207986305024798317236901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH5)) = q11EdgeS003G001082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F04AtanDown ^ 2) 4 1 q11EdgeS003G001082F04AtanH5 q11EdgeS003G001082F04AtanH4 q11EdgeS003G001082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26da0d35213d6ce3 : q11EdgeS003G001082F04AtanH3 = N3.frac (13143804858382873672921978714229196368401861087709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanH3_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 3 3 = q11EdgeS003G001082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH3 = N3.frac (13143804858382873672921978714229196368401861087709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26da0d35213d6ce3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F04AtanH4 = N3.frac (1207986305024798317236901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d123c8ec3d725ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1148295609793270240225 : Int) * (1207986305024798317236901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1387125370750370130169254316764401214504542725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH4) = N3.frac (-1387125370750370130169254316764401214504542725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1387125370750370130169254316764401214504542725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13143804858382873672921978714229196368401861087709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH4)) = N3.frac (13143804858382873672921978714229196368401861087709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13143804858382873672921978714229196368401861087709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13143804858382873672921978714229196368401861087709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH4)) = q11EdgeS003G001082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F04AtanDown ^ 2) 3 2 q11EdgeS003G001082F04AtanH4 q11EdgeS003G001082F04AtanH3 q11EdgeS003G001082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6b870a00fe3bd74e : q11EdgeS003G001082F04AtanH2 = N3.frac (15890842887709130030594750424785777000917531118549631301298623670044367609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanH2_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 2 4 = q11EdgeS003G001082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH2 = N3.frac (15890842887709130030594750424785777000917531118549631301298623670044367609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b870a00fe3bd74e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F04AtanH3 = N3.frac (13143804858382873672921978714229196368401861087709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26da0d35213d6ce3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1148295609793270240225 : Int) * (13143804858382873672921978714229196368401861087709 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-2156139059265787130985416380097928305964790666187864359166428317842075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH3) = N3.frac (-2156139059265787130985416380097928305964790666187864359166428317842075) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-2156139059265787130985416380097928305964790666187864359166428317842075 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15890842887709130030594750424785777000917531118549631301298623670044367609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH3)) = N3.frac (15890842887709130030594750424785777000917531118549631301298623670044367609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15890842887709130030594750424785777000917531118549631301298623670044367609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15890842887709130030594750424785777000917531118549631301298623670044367609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH3)) = q11EdgeS003G001082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F04AtanDown ^ 2) 2 3 q11EdgeS003G001082F04AtanH3 q11EdgeS003G001082F04AtanH2 q11EdgeS003G001082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28a9cc76d8023251 : q11EdgeS003G001082F04AtanH1 = N3.frac (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323) (((9 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanH1_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 1 5 = q11EdgeS003G001082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH1 = N3.frac (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28a9cc76d8023251
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F04AtanH2 = N3.frac (15890842887709130030594750424785777000917531118549631301298623670044367609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b870a00fe3bd74e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1148295609793270240225 : Int) * (15890842887709130030594750424785777000917531118549631301298623670044367609 : Int) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (-3649477024774201367650548370105610352980104814046506005535188906804350142758899102119927774405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH2) = N3.frac (-3649477024774201367650548370105610352980104814046506005535188906804350142758899102119927774405) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 320 : Nat) : Int) + (-3649477024774201367650548370105610352980104814046506005535188906804350142758899102119927774405 : Int) * 3) * (((9 * 2 ^ 320 : Nat) : Int) : Int) = (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323 : Int) * 3 * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH2)) = N3.frac (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323) (((9 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323 : Int) * ((9 * 2 ^ 320 : Nat) : Int) = (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323 : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH2)) = q11EdgeS003G001082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F04AtanDown ^ 2) 1 4 q11EdgeS003G001082F04AtanH2 q11EdgeS003G001082F04AtanH1 q11EdgeS003G001082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e927752afbd7c3e : q11EdgeS003G001082F04AtanH0 = N3.frac (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709) (((9 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanH0_exact : hsum (-q11EdgeS003G001082F04AtanDown ^ 2) 0 6 = q11EdgeS003G001082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge8 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (-1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F04AtanH0 = N3.frac (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e927752afbd7c3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F04AtanH1 = N3.frac (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323) (((9 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28a9cc76d8023251
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1148295609793270240225 : Int) * (6404311630737956045817414570138550733455133462255911803835589634559854827199162750966766333035323 : Int) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (-7354042929324374182838399853113791891392482405078734424498860062346067211562068356324903984531771622795080029620467675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH1) = N3.frac (-7354042929324374182838399853113791891392482405078734424498860062346067211562068356324903984531771622795080029620467675) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 400 : Nat) : Int) + (-7354042929324374182838399853113791891392482405078734424498860062346067211562068356324903984531771622795080029620467675 : Int) * 1) * (((9 * 2 ^ 400 : Nat) : Int) : Int) = (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709 : Int) * 1 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH1)) = N3.frac (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709) (((9 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709 : Int) * ((9 * 2 ^ 400 : Nat) : Int) = (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709 : Int) * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F04AtanDown ^ 2)) * q11EdgeS003G001082F04AtanH1)) = q11EdgeS003G001082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F04AtanDown ^ 2) 0 5 q11EdgeS003G001082F04AtanH1 q11EdgeS003G001082F04AtanH0 q11EdgeS003G001082F04AtanH1_exact hBridge33
theorem q11EdgeS003G001082F04AtanP0_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16c99d49a2f76d5a : q11EdgeS003G001082F04AtanP1 = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanP1_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP1 = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16c99d49a2f76d5a
  have hBridge2 : q11EdgeS003G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge10 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1148295609793270240225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04AtanP0 * (q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1148295609793270240225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1148295609793270240225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F04AtanP0 * (q11EdgeS003G001082F04AtanDown ^ 2)) = q11EdgeS003G001082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04AtanDown ^ 2) 0 q11EdgeS003G001082F04AtanP0 q11EdgeS003G001082F04AtanP1 q11EdgeS003G001082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3150932b2369c8a : q11EdgeS003G001082F04AtanP2 = N3.frac (1318582807470498348830763018076629208050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanP2_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP2 = N3.frac (1318582807470498348830763018076629208050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3150932b2369c8a
  have hBridge2 : q11EdgeS003G001082F04AtanP1 = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16c99d49a2f76d5a
  have hBridge3 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge10 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1148295609793270240225 : Int) * (1148295609793270240225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1318582807470498348830763018076629208050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04AtanP1 * (q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (1318582807470498348830763018076629208050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1318582807470498348830763018076629208050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1318582807470498348830763018076629208050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F04AtanP1 * (q11EdgeS003G001082F04AtanDown ^ 2)) = q11EdgeS003G001082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04AtanDown ^ 2) 1 q11EdgeS003G001082F04AtanP1 q11EdgeS003G001082F04AtanP2 q11EdgeS003G001082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d68d1e5819de47c5 : q11EdgeS003G001082F04AtanP3 = N3.frac (1514122848967258151442792607554426172345373806534195797711390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanP3_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP3 = N3.frac (1514122848967258151442792607554426172345373806534195797711390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d68d1e5819de47c5
  have hBridge2 : q11EdgeS003G001082F04AtanP2 = N3.frac (1318582807470498348830763018076629208050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3150932b2369c8a
  have hBridge3 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge10 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1318582807470498348830763018076629208050625 : Int) * (1148295609793270240225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1514122848967258151442792607554426172345373806534195797711390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04AtanP2 * (q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (1514122848967258151442792607554426172345373806534195797711390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1514122848967258151442792607554426172345373806534195797711390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1514122848967258151442792607554426172345373806534195797711390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F04AtanP2 * (q11EdgeS003G001082F04AtanDown ^ 2)) = q11EdgeS003G001082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04AtanDown ^ 2) 2 q11EdgeS003G001082F04AtanP2 q11EdgeS003G001082F04AtanP3 q11EdgeS003G001082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_044ae0be2121a807 : q11EdgeS003G001082F04AtanP4 = N3.frac (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanP4_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP4 = N3.frac (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_044ae0be2121a807
  have hBridge2 : q11EdgeS003G001082F04AtanP3 = N3.frac (1514122848967258151442792607554426172345373806534195797711390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d68d1e5819de47c5
  have hBridge3 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge10 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1514122848967258151442792607554426172345373806534195797711390625 : Int) * (1148295609793270240225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04AtanP3 * (q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F04AtanP3 * (q11EdgeS003G001082F04AtanDown ^ 2)) = q11EdgeS003G001082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04AtanDown ^ 2) 3 q11EdgeS003G001082F04AtanP3 q11EdgeS003G001082F04AtanP4 q11EdgeS003G001082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa31497928e4e5b7 : q11EdgeS003G001082F04AtanP5 = N3.frac (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanP5_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP5 = N3.frac (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa31497928e4e5b7
  have hBridge2 : q11EdgeS003G001082F04AtanP4 = N3.frac (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_044ae0be2121a807
  have hBridge3 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge10 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1738660620156781316201634032907021324358423773005274474035046279098965971312562890625 : Int) * (1148295609793270240225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04AtanP4 * (q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F04AtanP4 * (q11EdgeS003G001082F04AtanDown ^ 2)) = q11EdgeS003G001082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04AtanDown ^ 2) 4 q11EdgeS003G001082F04AtanP4 q11EdgeS003G001082F04AtanP5 q11EdgeS003G001082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b1914e31d4dd952 : q11EdgeS003G001082F04AtanP6 = N3.frac (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanP6_exact : (q11EdgeS003G001082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G001082F04AtanP6 = N3.frac (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4b1914e31d4dd952
  have hBridge2 : q11EdgeS003G001082F04AtanP5 = N3.frac (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa31497928e4e5b7
  have hBridge3 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33886510735 : Int) * (33886510735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1148295609793270240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F04AtanDown ^ 2) = (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanDown) := pow_two q11EdgeS003G001082F04AtanDown
  have hBridge10 : (q11EdgeS003G001082F04AtanDown ^ 2) = N3.frac (1148295609793270240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1996496357046476604789094310478156005851831121766173882788473106610972788188465066453251988431514150390625 : Int) * (1148295609793270240225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F04AtanP5 * (q11EdgeS003G001082F04AtanDown ^ 2)) = N3.frac (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F04AtanP5 * (q11EdgeS003G001082F04AtanDown ^ 2)) = q11EdgeS003G001082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F04AtanDown ^ 2) 5 q11EdgeS003G001082F04AtanP5 q11EdgeS003G001082F04AtanP6 q11EdgeS003G001082F04AtanP5_exact hBridge19
def q11EdgeS003G001082F04AtanSeries : QI := ⟨((12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Rat) / (117 * 2 ^ 520)), ((12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS003G001082F04AtanShifted : QI := ⟨((12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Rat) / (117 * 2 ^ 520)), ((12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Rat) / (117 * 2 ^ 520))⟩
def q11EdgeS003G001082F04AtanPositive : QI := ⟨((58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241 : Rat) / (11157989501953125 * 2 ^ 520)), ((58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS003G001082F04AtanValue : QI := ⟨((846616519171 : Rat) / 549755813888), ((211654129793 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a4d8b02883b5781f : q11EdgeS003G001082F04AtanSeries.lo = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b5ab38d726fc12c : q11EdgeS003G001082F04AtanSeries.hi = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanSeries_exact : atser q11EdgeS003G001082F04AtanRatio = q11EdgeS003G001082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082F04AtanRatio q11EdgeS003G001082F04AtanDown q11EdgeS003G001082F04AtanUp q11EdgeS003G001082F04AtanH0 q11EdgeS003G001082F04AtanP6 q11EdgeS003G001082F04AtanSeries
    q11EdgeS003G001082F04AtanDown_exact q11EdgeS003G001082F04AtanUp_exact q11EdgeS003G001082F04AtanH0_exact q11EdgeS003G001082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04AtanDown = N3.frac (33886510735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082F04AtanUp = N3.frac (2117906921) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G001082F04AtanH0 = N3.frac (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709) (((9 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e927752afbd7c3e
  have hBridge7 : q11EdgeS003G001082F04AtanP6 = N3.frac (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4b1914e31d4dd952
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33886510735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33886510735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((9 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (33886510735 : Int) * (23232894859852852932720434148173993077075959653057932881051435348803482530940008683310483275536708711300333467725106972709 : Int) * (((9 * 2 ^ 440 : Nat) : Int) : Int) = (787281741073530021425007224515958597054150189193774518150658942034387680190083573887993906854512642632046765863146613459726880531115 : Int) * 1099511627776 * ((9 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanH0) = N3.frac (787281741073530021425007224515958597054150189193774518150658942034387680190083573887993906854512642632046765863146613459726880531115) (((9 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33886510735 : Int) * (2292568001764726438963141235579836461069823531110750374056068326414701978037539919565364187925818289710446473306482871337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) = N3.frac (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) / (13 : Rat)) = N3.frac (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : ((787281741073530021425007224515958597054150189193774518150658942034387680190083573887993906854512642632046765863146613459726880531115 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanH0) - ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) / (13 : Rat))) = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((9 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt37 : ((787281741073530021425007224515958597054150189193774518150658942034387680190083573887993906854512642632046765863146613459726880531115 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (77687130202517901418262807748797292187586984671540049024356224834945282640594830717342750088332798857932384459343022764685054476318359375 : Int) * ((9 * 2 ^ 440 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (12372947913234344113643717764068941931298825925770175797186811298080379476866496217421456967133227388565854003116267414658940054468895128327206273641223895495 : Int) * ((9 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanH0) + ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) / (13 : Rat))) = N3.frac (12372947913234344113643717764068941931298825925770175797186811298080379476866496217421456967133227388565854003116267414658940054468895128327206273641223895495) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2117906921 : Int) * 1099511627776 - (33886510735 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G001082F04AtanUp - q11EdgeS003G001082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt47 : ((12372947913234344113643717764068941931298825925770175797186811298080379476866496217421456967133227388565854003116267414658940054468895128327206273641223895495 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 520 : Nat) : Int)) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * ((117 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanH0) + ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F04AtanUp - q11EdgeS003G001082F04AtanDown)) = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082F04AtanSeries.lo = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4d8b02883b5781f
  have hBridge52 : q11EdgeS003G001082F04AtanSeries.hi = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b5ab38d726fc12c
  have hInt53 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt54 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanH0) - ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) / (13 : Rat))) = q11EdgeS003G001082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt58 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanH0) + ((q11EdgeS003G001082F04AtanDown * q11EdgeS003G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F04AtanUp - q11EdgeS003G001082F04AtanDown)) = q11EdgeS003G001082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_598265f32632f8af : q11EdgeS003G001082F04AtanShifted.lo = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_748f29b7774457ea : q11EdgeS003G001082F04AtanShifted.hi = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanShifted_exact : atanS q11EdgeS003G001082F04AtanReduced = q11EdgeS003G001082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082F04AtanReduced q11EdgeS003G001082F04AtanRatio q11EdgeS003G001082F04AtanIndex q11EdgeS003G001082F04AtanSeries q11EdgeS003G001082F04AtanShifted
    q11EdgeS003G001082F04AtanIndex_exact q11EdgeS003G001082F04AtanRatio_exact q11EdgeS003G001082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04AtanSeries.lo = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4d8b02883b5781f
  have hBridge5 : q11EdgeS003G001082F04AtanSeries.hi = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b5ab38d726fc12c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt8 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt9 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082F04AtanSeries.lo) = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt13 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt14 : ((0 : Int) * ((117 * 2 ^ 520 : Nat) : Int) + (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * 1) * (((117 * 2 ^ 520 : Nat) : Int) : Int) = (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * 1 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082F04AtanSeries.hi) = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082F04AtanShifted.lo = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598265f32632f8af
  have hBridge17 : q11EdgeS003G001082F04AtanShifted.hi = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_748f29b7774457ea
  have hInt18 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt19 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt20 : (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082F04AtanSeries.lo) = q11EdgeS003G001082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt23 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt24 : (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * ((117 * 2 ^ 520 : Nat) : Int) = (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082F04AtanSeries.hi) = q11EdgeS003G001082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_12c80209f23c40f8 : q11EdgeS003G001082F04AtanPositive.lo = N3.frac (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4da30d30cddc233d : q11EdgeS003G001082F04AtanPositive.hi = N3.frac (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F04AtanPositive_exact : atanP q11EdgeS003G001082F04AtanMagnitude = q11EdgeS003G001082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082F04AtanMagnitude q11EdgeS003G001082F04AtanReduced q11EdgeS003G001082F04AtanShifted q11EdgeS003G001082F04AtanPositive
    q11EdgeS003G001082F04AtanReduced_exact q11EdgeS003G001082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04AtanMagnitude = N3.frac (34721972681684085324661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (34721972681684085324661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33651855303834085324660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082F04AtanShifted.lo = N3.frac (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_598265f32632f8af
  have hBridge24 : q11EdgeS003G001082F04AtanShifted.hi = N3.frac (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087) (((117 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_748f29b7774457ea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((117 * 2 ^ 520 : Nat) : Int) - (12372947913599588694030688855140588807184626383542761779878612922730900841142664710863369544687303202624282563741967165600144629347662541481683003022059846087 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241 : Int) * 100000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F04AtanShifted.hi) = N3.frac (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((117 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((117 * 2 ^ 520 : Nat) : Int) - (12372947913234344112245349420423619705770095386291824537810245573992658594428084170392441879602520435653684501526277035216157134200720718562875293067493426745 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487 : Int) * 200000000000000000000 * ((117 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F04AtanShifted.lo) = N3.frac (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082F04AtanPositive.lo = N3.frac (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12c80209f23c40f8
  have hBridge46 : q11EdgeS003G001082F04AtanPositive.hi = N3.frac (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4da30d30cddc233d
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F04AtanShifted.hi) = q11EdgeS003G001082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F04AtanShifted.lo) = q11EdgeS003G001082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082F04AtanValue_exact : atanI q11EdgeS003G001082F04AtanArgument = q11EdgeS003G001082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082F04AtanArgument q11EdgeS003G001082F04AtanMagnitude q11EdgeS003G001082F04AtanPositive q11EdgeS003G001082F04AtanValue
    q11EdgeS003G001082F04AtanMagnitude_exact q11EdgeS003G001082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04AtanArgument = N3.frac (34721972681684085324661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (34721972681684085324661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34721972681684085324661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F04AtanPositive.lo = N3.frac (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12c80209f23c40f8
  have hBridge10 : q11EdgeS003G001082F04AtanPositive.hi = N3.frac (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4da30d30cddc233d
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1693233038342 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14388211966091168029071350454853118026018447714775481265200165794022859011469605964331779574237098463453080808170285741250522017692478052542695610993016166235230503243350016 rfl
  have hInt13 : (58979434069320405895984089915807341001675664794067500458354238147111190505293772136929702418797718162465922270919648877549344698422962123887085479116808506348472058167531241 : Int) * 1099511627776 < ((1693233038342 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23910458146293691850082968998029792054916264223928376771754343212701906406465086327802480505975980175212293396122167089557319883894381046181248161802683033764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS003G001082F04AtanPositive.lo) = N3.frac (1693233038342) 1099511627776 := root129_rdn_cert (1693233038342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1693233038344 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14388212323269882044316680965987735602127563725081484471830465425512254872253257182017269290851307303037748134246138699211424898762937132547828836438614676699720171663654911 rfl
  have hInt17 : (58979434069355238333861105291927447931745277009203288875991078697918204882788818857652158306232543789050590121138342189976373990169955186277857906813464117163251139824478487 : Int) * 1099511627776 ≤ (1693233038344 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23910457789114977834837638486895174478807148213622373565124043581212510545681435110116990789361771335627626070046314131596417002823921966176114936357084523300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS003G001082F04AtanPositive.hi) = N3.frac (1693233038344) 1099511627776 := root129_rup_cert (1693233038344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082F04AtanValue.lo = N3.frac (846616519171) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082F04AtanValue.hi = N3.frac (211654129793) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693233038342 : Int) * 549755813888 = (846616519171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082F04AtanPositive.lo) = q11EdgeS003G001082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693233038344 : Int) * 137438953472 = (211654129793 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082F04AtanPositive.hi) = q11EdgeS003G001082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082F04 : EV := ⟨⟨((7396551831555 : Rat) / 1099511627776), ((924568978979 : Rat) / 137438953472)⟩, ⟨((2121741486851 : Rat) / 1099511627776), ((2121741486891 : Rat) / 1099511627776)⟩, ⟨((846616519171 : Rat) / 549755813888), ((211654129793 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G001082F04AtU_exact : edge q11EdgeS003G001082F04U q11EdgeS003G001082Y = q11EdgeS003G001082F04 := by
  refine q11Edge082_exact q11EdgeS003G001082F04U q11EdgeS003G001082Y q11EdgeS003G001082F04LogArgument q11EdgeS003G001082F04AtanArgument q11EdgeS003G001082F04LogValue q11EdgeS003G001082F04AtanValue q11EdgeS003G001082F04
    q11EdgeS003G001082F04LogArgument_exact q11EdgeS003G001082F04AtanArgument_exact q11EdgeS003G001082F04LogValue_exact q11EdgeS003G001082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F04U = N3.frac (34721972681684085324661) (5043673888841805445000) := rfl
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
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (34721972681684085324661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34721972681684085324661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082F04LogValue.lo = N3.frac (2121741486851) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G001082F04LogValue.hi = N3.frac (2121741486891) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2121741486851 : Int) * (1099511627776 : Int) = (2121741486851 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) = N3.frac (2121741486851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2121741486891 : Int) * (1099511627776 : Int) = (2121741486891 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) = N3.frac (2121741486891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082F04AtanValue.lo = N3.frac (846616519171) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082F04AtanValue.hi = N3.frac (211654129793) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2121741486851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022229859075 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022229859075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (221823123499670463527626001612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34721972681684085324661 : Int) * (1022229859075 : Int) * (221823123499670463527626001612800 : Int) = (1419753489648156895003939586085943 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) - (1 : Rat))) = N3.frac (1419753489648156895003939586085943) (221823123499670463527626001612800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (846616519171 : Int) * (4332482880852938740773945344 : Int) = (1415592264905882462128671875 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.lo) = N3.frac (1415592264905882462128671875) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (221823123499670463527626001612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (221823123499670463527626001612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1419753489648156895003939586085943 : Int) * 4332482880852938740773945344 + (1415592264905882462128671875 : Int) * 221823123499670463527626001612800) * (221823123499670463527626001612800 : Int) = (1492231813611338077064927586085943 : Int) * 221823123499670463527626001612800 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.lo)) = N3.frac (1492231813611338077064927586085943) (221823123499670463527626001612800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2121741486891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022229859115 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022229859115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1109115617498352317638130008064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34721972681684085324661 : Int) * (1022229859115 : Int) * (1109115617498352317638130008064000 : Int) = (7098767448518560256473170613027003 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) - (1 : Rat))) = N3.frac (7098767448518560256473170613027003) (1109115617498352317638130008064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083120720213234685193486336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (211654129793 : Int) * (1083120720213234685193486336 : Int) = (353898066226888630132890625 : Int) * 1008734777768361089 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.hi) = N3.frac (353898066226888630132890625) (1083120720213234685193486336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1109115617498352317638130008064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083120720213234685193486336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1109115617498352317638130008064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7098767448518560256473170613027003 : Int) * 1083120720213234685193486336 + (353898066226888630132890625 : Int) * 1109115617498352317638130008064000) * (1109115617498352317638130008064000 : Int) = (7461159068334894213729250613027003 : Int) * 1109115617498352317638130008064000 * 1083120720213234685193486336 := rfl
  have hBridge77 : ((q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.hi)) = N3.frac (7461159068334894213729250613027003) (1109115617498352317638130008064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (221823123499670463527626001612800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7396551831555 : Int) * 221823123499670463527626001612800 ≤ (1492231813611338077064927586085943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196433678910334046724332630048768 rfl
  have hInt80 : (1492231813611338077064927586085943 : Int) * 1099511627776 < ((7396551831555 : Int)+1) * 221823123499670463527626001612800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25389444589336416803293371564031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.lo))) = N3.frac (7396551831555) 1099511627776 := root129_rdn_cert (7396551831555 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1109115617498352317638130008064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7396551831832 : Int)-1) * 1109115617498352317638130008064000 < (7461159068334894213729250613027003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754602187677106354855937287651327 rfl
  have hInt84 : (7461159068334894213729250613027003 : Int) * 1099511627776 ≤ (7396551831832 : Int) * 1109115617498352317638130008064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354513429821245962782192720412672 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.hi))) = N3.frac (7396551831832) 1099511627776 := root129_rup_cert (7396551831832 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082F04.g.lo = N3.frac (7396551831555) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7396551831555 : Int) * 1099511627776 = (7396551831555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.lo))) = q11EdgeS003G001082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082F04.g.hi = N3.frac (924568978979) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7396551831832 : Int) * 137438953472 = (924568978979 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F04AtanValue.hi))) = q11EdgeS003G001082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082F04.l.lo = N3.frac (2121741486851) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2121741486851 : Int) * 1099511627776 = (2121741486851 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.lo) = q11EdgeS003G001082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082F04.l.hi = N3.frac (2121741486891) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2121741486891 : Int) * 1099511627776 = (2121741486891 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F04LogValue.hi) = q11EdgeS003G001082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082F04.a.lo = N3.frac (846616519171) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846616519171 : Int) * 549755813888 = (846616519171 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082F04AtanValue.lo = q11EdgeS003G001082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082F04.a.hi = N3.frac (211654129793) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211654129793 : Int) * 137438953472 = (211654129793 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G001082F04AtanValue.hi = q11EdgeS003G001082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082F04_exact : edge (q11EdgeS003G001082X + frequencyEdge 4) q11EdgeS003G001082Y = q11EdgeS003G001082F04 := by
  rw [q11EdgeS003G001082F04U_exact]
  exact q11EdgeS003G001082F04AtU_exact

end Li2Lean.P0.Q11Data
end
