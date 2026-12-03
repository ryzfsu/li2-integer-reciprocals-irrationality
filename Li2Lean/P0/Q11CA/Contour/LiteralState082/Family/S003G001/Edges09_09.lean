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
def q11EdgeS003G001082F00U : Rat := ((14547277126316863544661 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082F00LogArgument : Rat := ((212768422992238383137343391954507133541604921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082F00AtanArgument : Rat := ((14547277126316863544661 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082F00U_exact : q11EdgeS003G001082X + frequencyEdge 0 = q11EdgeS003G001082F00U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 2 + (1 : Int) * 5043673888841805445000) * (5043673888841805445000 : Int) = (14547277126316863544661 : Int) * 5043673888841805445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G001082X + frequencyEdge 0) = N3.frac (14547277126316863544661) (5043673888841805445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082F00U = N3.frac (14547277126316863544661) (5043673888841805445000) := rfl
  have hInt9 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14547277126316863544661 : Int) * 5043673888841805445000 = (14547277126316863544661 : Int) * 5043673888841805445000 := rfl
  have hBridge12 : (q11EdgeS003G001082X + frequencyEdge 0) = q11EdgeS003G001082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082F00LogArgument_exact : q11EdgeS003G001082F00U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082F00LogArgument := by
  have hBridge1 : q11EdgeS003G001082F00U = N3.frac (14547277126316863544661) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14547277126316863544661 : Int) * (14547277126316863544661 : Int) * (25438646296984620828154076727231648025000000 : Int) = (211623271789861823466720891954507133541604921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082F00U * q11EdgeS003G001082F00U) = N3.frac (211623271789861823466720891954507133541604921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00U ^ 2) = (q11EdgeS003G001082F00U * q11EdgeS003G001082F00U) := pow_two q11EdgeS003G001082F00U
  have hBridge8 : (q11EdgeS003G001082F00U ^ 2) = N3.frac (211623271789861823466720891954507133541604921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211623271789861823466720891954507133541604921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (212768422992238383137343391954507133541604921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082F00U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (212768422992238383137343391954507133541604921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082F00LogArgument = N3.frac (212768422992238383137343391954507133541604921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212768422992238383137343391954507133541604921 : Int) * 25438646296984620828154076727231648025000000 = (212768422992238383137343391954507133541604921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082F00U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082F00AtanArgument_exact : q11EdgeS003G001082F00U / q11EdgeS003G001082Y = q11EdgeS003G001082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G001082F00U = N3.frac (14547277126316863544661) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14547277126316863544661 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (14547277126316863544661 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082F00U / q11EdgeS003G001082Y) = N3.frac (14547277126316863544661) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082F00AtanArgument = N3.frac (14547277126316863544661) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14547277126316863544661 : Int) * 1070117377850000000000 = (14547277126316863544661 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082F00U / q11EdgeS003G001082Y) = q11EdgeS003G001082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082F00LogK : Int := 3
def q11EdgeS003G001082F00LogDown : Rat := ((1149537166661 : Rat) / 1099511627776)
def q11EdgeS003G001082F00LogUp : Rat := ((574768583331 : Rat) / 549755813888)
def q11EdgeS003G001082F00LogY : Rat := ((50025538885 : Rat) / 2249048794437)
theorem q11EdgeS003G001082F00LogK_exact : logRed q11EdgeS003G001082F00LogArgument = q11EdgeS003G001082F00LogK := by
  have hBridge1 : q11EdgeS003G001082F00LogArgument = N3.frac (212768422992238383137343391954507133541604921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8208537491324143798227745486460011627873481 : Int) * 212768422992238383137343391954507133541604921 + (-68656073782854036131210022961876062096619483 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082F00LogArgument.num = (212768422992238383137343391954507133541604921 : Int) ∧ q11EdgeS003G001082F00LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (8208537491324143798227745486460011627873481) (-68656073782854036131210022961876062096619483) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212768422992238383137343391954507133541604921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212768422992238383137343391954507133541604921 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212768422992238383137343391954507133541604921 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203509170375876966625232613817853184200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212768422992238383137343391954507133541604921 : Int) * 1 * (203509170375876966625232613817853184200000000 : Int) = (212768422992238383137343391954507133541604921 : Int) * 25438646296984620828154076727231648025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082F00LogArgument / pow2z (3 : Int)) = N3.frac (212768422992238383137343391954507133541604921) (203509170375876966625232613817853184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203509170375876966625232613817853184200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203509170375876966625232613817853184199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212768422992238383137343391954507133541604921 : Int) * 3 ≤ (4 : Int) * 203509170375876966625232613817853184200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175731412526792717088900279407891336175185237 rfl
  have hBridge42 : (q11EdgeS003G001082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203509170375876966625232613817853184200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203509170375876966625232613817853184199999999 rfl
  have hInt45 : (2 : Int) * 203509170375876966625232613817853184200000000 ≤ (212768422992238383137343391954507133541604921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231286928224961216161564948227815032224814763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G001082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212768422992238383137343391954507133541604921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G001082F00LogDown_exact : rdn (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK) = q11EdgeS003G001082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogArgument = N3.frac (212768422992238383137343391954507133541604921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203509170375876966625232613817853184200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212768422992238383137343391954507133541604921 : Int) * 1 * (203509170375876966625232613817853184200000000 : Int) = (212768422992238383137343391954507133541604921 : Int) * 25438646296984620828154076727231648025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK) = N3.frac (212768422992238383137343391954507133541604921) (203509170375876966625232613817853184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203509170375876966625232613817853184200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149537166661 : Int) * 203509170375876966625232613817853184200000000 ≤ (212768422992238383137343391954507133541604921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112204659665624741951173237188902552001885696 rfl
  have hInt18 : (212768422992238383137343391954507133541604921 : Int) * 1099511627776 < ((1149537166661 : Int)+1) * 203509170375876966625232613817853184200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91304510710252224674059376628950632198114303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK)) = N3.frac (1149537166661) 1099511627776 := root129_rdn_cert (1149537166661 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F00LogDown = N3.frac (1149537166661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149537166661 : Int) * 1099511627776 = (1149537166661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK)) = q11EdgeS003G001082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F00LogUp_exact : rup (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK) = q11EdgeS003G001082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogArgument = N3.frac (212768422992238383137343391954507133541604921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203509170375876966625232613817853184200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212768422992238383137343391954507133541604921 : Int) * 1 * (203509170375876966625232613817853184200000000 : Int) = (212768422992238383137343391954507133541604921 : Int) * 25438646296984620828154076727231648025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK) = N3.frac (212768422992238383137343391954507133541604921) (203509170375876966625232613817853184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203509170375876966625232613817853184200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149537166662 : Int)-1) * 203509170375876966625232613817853184200000000 < (212768422992238383137343391954507133541604921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112204659665624741951173237188902552001885695 rfl
  have hInt18 : (212768422992238383137343391954507133541604921 : Int) * 1099511627776 ≤ (1149537166662 : Int) * 203509170375876966625232613817853184200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91304510710252224674059376628950632198114304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK)) = N3.frac (1149537166662) 1099511627776 := root129_rup_cert (1149537166662 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082F00LogUp = N3.frac (574768583331) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149537166662 : Int) * 549755813888 = (574768583331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082F00LogArgument / pow2z q11EdgeS003G001082F00LogK)) = q11EdgeS003G001082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082F00LogY_exact : logCoordinate q11EdgeS003G001082F00LogDown = q11EdgeS003G001082F00LogY := by
  have hBridge1 : q11EdgeS003G001082F00LogDown = N3.frac (1149537166661) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1149537166661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50025538885 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082F00LogDown - (1 : Rat)) = N3.frac (50025538885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1149537166661 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2249048794437 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082F00LogDown + (1 : Rat)) = N3.frac (2249048794437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50025538885 : Int) * 1099511627776 * (2249048794437 : Int) = (50025538885 : Int) * 1099511627776 * (2249048794437 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082F00LogDown - (1 : Rat)) / (q11EdgeS003G001082F00LogDown + (1 : Rat))) = N3.frac (50025538885) (2249048794437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082F00LogDown = ((q11EdgeS003G001082F00LogDown - (1 : Rat)) / (q11EdgeS003G001082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082F00LogDown = N3.frac (50025538885) (2249048794437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt23 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50025538885 : Int) * 2249048794437 = (50025538885 : Int) * 2249048794437 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082F00LogDown = q11EdgeS003G001082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082F00LogH0 : Rat := ((36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164 : Rat) / 36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339)
def q11EdgeS003G001082F00LogH1 : Rat := ((2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057 : Rat) / 7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731)
def q11EdgeS003G001082F00LogH2 : Rat := ((1424096635989221586336214041196120501581692029609781733983623790165442475424 : Rat) / 7117966773026435220928697073809386468443737616608611650096960378335602416495)
def q11EdgeS003G001082F00LogH3 : Rat := ((281549882745620090175961465308789270047904072627271 : Rat) / 1970090770482337843139442183564565040090785723295997)
def q11EdgeS003G001082F00LogH4 : Rat := ((6184772029801151747445076 : Rat) / 55640425277343753903616659)
def q11EdgeS003G001082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F00LogP1 : Rat := ((2502554540734647043225 : Rat) / 5058220479758523082146969)
def q11EdgeS003G001082F00LogP2 : Rat := ((6262779229351600187180306261119235018400625 : Rat) / 25585594421848543417395353033306039481698515886961)
def q11EdgeS003G001082F00LogP3 : Rat := ((15672946598032480547907022443788735621306668418029397624742015625 : Rat) / 129417577691389731289612674069261572153522502120156575456308370515192771209)
def q11EdgeS003G001082F00LogP4 : Rat := ((39222403675597823139494290951617617130503832172568264143544132777239247382333000390625 : Rat) / 654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521)
def q11EdgeS003G001082F00LogP5 : Rat := ((98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625 : Rat) / 3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849)
def q11EdgeS003G001082F00LogP6 : Rat := ((245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625 : Rat) / 16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681)
theorem q11EdgeS003G001082F00LogH6_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 6 0 = q11EdgeS003G001082F00LogH6 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082F00LogH5_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 5 1 = q11EdgeS003G001082F00LogH5 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2502554540734647043225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5058220479758523082146969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH6)) = q11EdgeS003G001082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 5 0 q11EdgeS003G001082F00LogH6 q11EdgeS003G001082F00LogH5 q11EdgeS003G001082F00LogH6_exact hBridge32
theorem q11EdgeS003G001082F00LogH4_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 4 2 = q11EdgeS003G001082F00LogH4 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH4 = N3.frac (6184772029801151747445076) (55640425277343753903616659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55640425277343753903616659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2502554540734647043225 : Int) * (1 : Int) * (55640425277343753903616659 : Int) = (2502554540734647043225 : Int) * 5058220479758523082146969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH5) = N3.frac (2502554540734647043225) (55640425277343753903616659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55640425277343753903616659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55640425277343753903616659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55640425277343753903616659 + (2502554540734647043225 : Int) * 9) * (55640425277343753903616659 : Int) = (6184772029801151747445076 : Int) * 9 * 55640425277343753903616659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH5)) = N3.frac (6184772029801151747445076) (55640425277343753903616659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55640425277343753903616659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55640425277343753903616659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6184772029801151747445076 : Int) * 55640425277343753903616659 = (6184772029801151747445076 : Int) * 55640425277343753903616659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH5)) = q11EdgeS003G001082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 4 1 q11EdgeS003G001082F00LogH5 q11EdgeS003G001082F00LogH4 q11EdgeS003G001082F00LogH5_exact hBridge32
theorem q11EdgeS003G001082F00LogH3_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 3 3 = q11EdgeS003G001082F00LogH3 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH3 = N3.frac (281549882745620090175961465308789270047904072627271) (1970090770482337843139442183564565040090785723295997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F00LogH4 = N3.frac (6184772029801151747445076) (55640425277343753903616659) := rfl
  have hInt19 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55640425277343753903616659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281441538640333977591348883366366434298683674756571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2502554540734647043225 : Int) * (6184772029801151747445076 : Int) * (281441538640333977591348883366366434298683674756571 : Int) = (15477729326587512087511706060405107031485410100 : Int) * 5058220479758523082146969 * 55640425277343753903616659 := rfl
  have hBridge23 : ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH4) = N3.frac (15477729326587512087511706060405107031485410100) (281441538640333977591348883366366434298683674756571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281441538640333977591348883366366434298683674756571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1970090770482337843139442183564565040090785723295997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281441538640333977591348883366366434298683674756571 + (15477729326587512087511706060405107031485410100 : Int) * 7) * (1970090770482337843139442183564565040090785723295997 : Int) = (281549882745620090175961465308789270047904072627271 : Int) * 7 * 281441538640333977591348883366366434298683674756571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH4)) = N3.frac (281549882745620090175961465308789270047904072627271) (1970090770482337843139442183564565040090785723295997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1970090770482337843139442183564565040090785723295997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1970090770482337843139442183564565040090785723295997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281549882745620090175961465308789270047904072627271 : Int) * 1970090770482337843139442183564565040090785723295997 = (281549882745620090175961465308789270047904072627271 : Int) * 1970090770482337843139442183564565040090785723295997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH4)) = q11EdgeS003G001082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 3 2 q11EdgeS003G001082F00LogH4 q11EdgeS003G001082F00LogH3 q11EdgeS003G001082F00LogH4_exact hBridge32
theorem q11EdgeS003G001082F00LogH2_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 2 4 = q11EdgeS003G001082F00LogH2 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH2 = N3.frac (1424096635989221586336214041196120501581692029609781733983623790165442475424) (7117966773026435220928697073809386468443737616608611650096960378335602416495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F00LogH3 = N3.frac (281549882745620090175961465308789270047904072627271) (1970090770482337843139442183564565040090785723295997) := rfl
  have hInt19 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1970090770482337843139442183564565040090785723295997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1423593354605287044185739414761877293688747523321722330019392075667120483299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2502554540734647043225 : Int) * (281549882745620090175961465308789270047904072627271 : Int) * (1423593354605287044185739414761877293688747523321722330019392075667120483299 : Int) = (100656276786908430094925286848641578588901257611880792846342899664398425 : Int) * 5058220479758523082146969 * 1970090770482337843139442183564565040090785723295997 := rfl
  have hBridge23 : ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH3) = N3.frac (100656276786908430094925286848641578588901257611880792846342899664398425) (1423593354605287044185739414761877293688747523321722330019392075667120483299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1423593354605287044185739414761877293688747523321722330019392075667120483299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7117966773026435220928697073809386468443737616608611650096960378335602416495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1423593354605287044185739414761877293688747523321722330019392075667120483299 + (100656276786908430094925286848641578588901257611880792846342899664398425 : Int) * 5) * (7117966773026435220928697073809386468443737616608611650096960378335602416495 : Int) = (1424096635989221586336214041196120501581692029609781733983623790165442475424 : Int) * 5 * 1423593354605287044185739414761877293688747523321722330019392075667120483299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH3)) = N3.frac (1424096635989221586336214041196120501581692029609781733983623790165442475424) (7117966773026435220928697073809386468443737616608611650096960378335602416495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7117966773026435220928697073809386468443737616608611650096960378335602416495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7117966773026435220928697073809386468443737616608611650096960378335602416495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1424096635989221586336214041196120501581692029609781733983623790165442475424 : Int) * 7117966773026435220928697073809386468443737616608611650096960378335602416495 = (1424096635989221586336214041196120501581692029609781733983623790165442475424 : Int) * 7117966773026435220928697073809386468443737616608611650096960378335602416495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH3)) = q11EdgeS003G001082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 2 3 q11EdgeS003G001082F00LogH3 q11EdgeS003G001082F00LogH2 q11EdgeS003G001082F00LogH3_exact hBridge32
theorem q11EdgeS003G001082F00LogH1_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 1 5 = q11EdgeS003G001082F00LogH1 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH1 = N3.frac (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057) (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F00LogH2 = N3.frac (1424096635989221586336214041196120501581692029609781733983623790165442475424) (7117966773026435220928697073809386468443737616608611650096960378335602416495) := rfl
  have hInt19 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7117966773026435220928697073809386468443737616608611650096960378335602416495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2502554540734647043225 : Int) * (1424096635989221586336214041196120501581692029609781733983623790165442475424 : Int) * (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) = (712775900567952450969569035315668419545159767681913538427033060627843627199395954620813265640480 : Int) * 5058220479758523082146969 * 7117966773026435220928697073809386468443737616608611650096960378335602416495 := rfl
  have hBridge23 : ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH2) = N3.frac (712775900567952450969569035315668419545159767681913538427033060627843627199395954620813265640480) (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 + (712775900567952450969569035315668419545159767681913538427033060627843627199395954620813265640480 : Int) * 3) * (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) = (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057 : Int) * 3 * 7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH2)) = N3.frac (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057) (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057 : Int) * 7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 = (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057 : Int) * 7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH2)) = q11EdgeS003G001082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 1 4 q11EdgeS003G001082F00LogH2 q11EdgeS003G001082F00LogH1 q11EdgeS003G001082F00LogH2_exact hBridge32
theorem q11EdgeS003G001082F00LogH0_exact : hsum (q11EdgeS003G001082F00LogY ^ 2) 0 6 = q11EdgeS003G001082F00LogH0 := by
  have hBridge1 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt2 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge6 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge8 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082F00LogH0 = N3.frac (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164) (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082F00LogH1 = N3.frac (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057) (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731) := rfl
  have hInt19 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2502554540734647043225 : Int) * (2400995796271434721661913002865123771203715016864085999985655932507076850862332979036956825874964057 : Int) * (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) = (6008622932243878497535120728202673746939822412307865618489274980355098278482938481554518346952287013313192298028200363825 : Int) * 5058220479758523082146969 * 7200849061112600307632830301489424308352509571289212259341686698339347021705400749247008037827970731 := rfl
  have hBridge23 : ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH1) = N3.frac (6008622932243878497535120728202673746939822412307865618489274980355098278482938481554518346952287013313192298028200363825) (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 + (6008622932243878497535120728202673746939822412307865618489274980355098278482938481554518346952287013313192298028200363825 : Int) * 1) * (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) = (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164 : Int) * 1 * 36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH1)) = N3.frac (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164) (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164 : Int) * 36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 = (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164 : Int) * 36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082F00LogY ^ 2) * q11EdgeS003G001082F00LogH1)) = q11EdgeS003G001082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 0 5 q11EdgeS003G001082F00LogH1 q11EdgeS003G001082F00LogH0 q11EdgeS003G001082F00LogH1_exact hBridge32
theorem q11EdgeS003G001082F00LogP0_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F00LogP0 := by
  have hBridge1 : q11EdgeS003G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082F00LogP1_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F00LogP1 := by
  have hBridge1 : q11EdgeS003G001082F00LogP1 = N3.frac (2502554540734647043225) (5058220479758523082146969) := rfl
  have hBridge2 : q11EdgeS003G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt4 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge8 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge10 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2502554540734647043225 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 1 * 5058220479758523082146969 := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogP0 * (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2502554540734647043225 : Int) * 5058220479758523082146969 = (2502554540734647043225 : Int) * 5058220479758523082146969 := rfl
  have hBridge19 : (q11EdgeS003G001082F00LogP0 * (q11EdgeS003G001082F00LogY ^ 2)) = q11EdgeS003G001082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 0 q11EdgeS003G001082F00LogP0 q11EdgeS003G001082F00LogP1 q11EdgeS003G001082F00LogP0_exact hBridge19
theorem q11EdgeS003G001082F00LogP2_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F00LogP2 := by
  have hBridge1 : q11EdgeS003G001082F00LogP2 = N3.frac (6262779229351600187180306261119235018400625) (25585594421848543417395353033306039481698515886961) := rfl
  have hBridge2 : q11EdgeS003G001082F00LogP1 = N3.frac (2502554540734647043225) (5058220479758523082146969) := rfl
  have hBridge3 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt4 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge8 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge10 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge9.trans hBridge8
  have hInt11 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25585594421848543417395353033306039481698515886961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2502554540734647043225 : Int) * (2502554540734647043225 : Int) * (25585594421848543417395353033306039481698515886961 : Int) = (6262779229351600187180306261119235018400625 : Int) * 5058220479758523082146969 * 5058220479758523082146969 := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogP1 * (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (6262779229351600187180306261119235018400625) (25585594421848543417395353033306039481698515886961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25585594421848543417395353033306039481698515886961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25585594421848543417395353033306039481698515886961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6262779229351600187180306261119235018400625 : Int) * 25585594421848543417395353033306039481698515886961 = (6262779229351600187180306261119235018400625 : Int) * 25585594421848543417395353033306039481698515886961 := rfl
  have hBridge19 : (q11EdgeS003G001082F00LogP1 * (q11EdgeS003G001082F00LogY ^ 2)) = q11EdgeS003G001082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 1 q11EdgeS003G001082F00LogP1 q11EdgeS003G001082F00LogP2 q11EdgeS003G001082F00LogP1_exact hBridge19
theorem q11EdgeS003G001082F00LogP3_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F00LogP3 := by
  have hBridge1 : q11EdgeS003G001082F00LogP3 = N3.frac (15672946598032480547907022443788735621306668418029397624742015625) (129417577691389731289612674069261572153522502120156575456308370515192771209) := rfl
  have hBridge2 : q11EdgeS003G001082F00LogP2 = N3.frac (6262779229351600187180306261119235018400625) (25585594421848543417395353033306039481698515886961) := rfl
  have hBridge3 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt4 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge8 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge10 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge9.trans hBridge8
  have hInt11 : (25585594421848543417395353033306039481698515886961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129417577691389731289612674069261572153522502120156575456308370515192771209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6262779229351600187180306261119235018400625 : Int) * (2502554540734647043225 : Int) * (129417577691389731289612674069261572153522502120156575456308370515192771209 : Int) = (15672946598032480547907022443788735621306668418029397624742015625 : Int) * 25585594421848543417395353033306039481698515886961 * 5058220479758523082146969 := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogP2 * (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (15672946598032480547907022443788735621306668418029397624742015625) (129417577691389731289612674069261572153522502120156575456308370515192771209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129417577691389731289612674069261572153522502120156575456308370515192771209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129417577691389731289612674069261572153522502120156575456308370515192771209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15672946598032480547907022443788735621306668418029397624742015625 : Int) * 129417577691389731289612674069261572153522502120156575456308370515192771209 = (15672946598032480547907022443788735621306668418029397624742015625 : Int) * 129417577691389731289612674069261572153522502120156575456308370515192771209 := rfl
  have hBridge19 : (q11EdgeS003G001082F00LogP2 * (q11EdgeS003G001082F00LogY ^ 2)) = q11EdgeS003G001082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 2 q11EdgeS003G001082F00LogP2 q11EdgeS003G001082F00LogP3 q11EdgeS003G001082F00LogP2_exact hBridge19
theorem q11EdgeS003G001082F00LogP4_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F00LogP4 := by
  have hBridge1 : q11EdgeS003G001082F00LogP4 = N3.frac (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625) (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521) := rfl
  have hBridge2 : q11EdgeS003G001082F00LogP3 = N3.frac (15672946598032480547907022443788735621306668418029397624742015625) (129417577691389731289612674069261572153522502120156575456308370515192771209) := rfl
  have hBridge3 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt4 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge8 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge10 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge9.trans hBridge8
  have hInt11 : (129417577691389731289612674069261572153522502120156575456308370515192771209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15672946598032480547907022443788735621306668418029397624742015625 : Int) * (2502554540734647043225 : Int) * (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 : Int) = (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625 : Int) * 129417577691389731289612674069261572153522502120156575456308370515192771209 * 5058220479758523082146969 := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogP3 * (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625) (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625 : Int) * 654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 = (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625 : Int) * 654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 := rfl
  have hBridge19 : (q11EdgeS003G001082F00LogP3 * (q11EdgeS003G001082F00LogY ^ 2)) = q11EdgeS003G001082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 3 q11EdgeS003G001082F00LogP3 q11EdgeS003G001082F00LogP4 q11EdgeS003G001082F00LogP3_exact hBridge19
theorem q11EdgeS003G001082F00LogP5_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F00LogP5 := by
  have hBridge1 : q11EdgeS003G001082F00LogP5 = N3.frac (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625) (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849) := rfl
  have hBridge2 : q11EdgeS003G001082F00LogP4 = N3.frac (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625) (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521) := rfl
  have hBridge3 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt4 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge8 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge10 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge9.trans hBridge8
  have hInt11 : (654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39222403675597823139494290951617617130503832172568264143544132777239247382333000390625 : Int) * (2502554540734647043225 : Int) * (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 : Int) = (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625 : Int) * 654622641919327300693893663771765846213864506480837478121971518030849729245945522658818912529815521 * 5058220479758523082146969 := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogP4 * (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625) (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625 : Int) * 3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 = (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625 : Int) * 3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 := rfl
  have hBridge19 : (q11EdgeS003G001082F00LogP4 * (q11EdgeS003G001082F00LogY ^ 2)) = q11EdgeS003G001082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 4 q11EdgeS003G001082F00LogP4 q11EdgeS003G001082F00LogP5 q11EdgeS003G001082F00LogP4_exact hBridge19
theorem q11EdgeS003G001082F00LogP6_exact : (q11EdgeS003G001082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F00LogP6 := by
  have hBridge1 : q11EdgeS003G001082F00LogP6 = N3.frac (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625) (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681) := rfl
  have hBridge2 : q11EdgeS003G001082F00LogP5 = N3.frac (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625) (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849) := rfl
  have hBridge3 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hInt4 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge8 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge10 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge9.trans hBridge8
  have hInt11 : (3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98156204416894642400313803978727555663297891646603522152454484379568371319936186587235627026815426259765625 : Int) * (2502554540734647043225 : Int) * (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 : Int) = (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625 : Int) * 3311225653869971602265483614888000959791846492535951544145730062857529465338533610171172441019638089945902601635950179305849 * 5058220479758523082146969 := rfl
  have hBridge15 : (q11EdgeS003G001082F00LogP5 * (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625) (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625 : Int) * 16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 = (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625 : Int) * 16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 := rfl
  have hBridge19 : (q11EdgeS003G001082F00LogP5 * (q11EdgeS003G001082F00LogY ^ 2)) = q11EdgeS003G001082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00LogY ^ 2) 5 q11EdgeS003G001082F00LogP5 q11EdgeS003G001082F00LogP6 q11EdgeS003G001082F00LogP5_exact hBridge19
def q11EdgeS003G001082F00LogPositive : QI := ⟨((291911380663 : Rat) / 137438953472), ((1167645522653 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082F00LogPositive_exact : logPos q11EdgeS003G001082F00LogArgument q11EdgeS003G001082F00LogK = q11EdgeS003G001082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082F00LogArgument q11EdgeS003G001082F00LogK q11EdgeS003G001082F00LogDown q11EdgeS003G001082F00LogUp q11EdgeS003G001082F00LogY q11EdgeS003G001082F00LogH0 q11EdgeS003G001082F00LogP6 q11EdgeS003G001082F00LogPositive
    q11EdgeS003G001082F00LogDown_exact q11EdgeS003G001082F00LogUp_exact q11EdgeS003G001082F00LogY_exact q11EdgeS003G001082F00LogH0_exact q11EdgeS003G001082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00LogDown = N3.frac (1149537166661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082F00LogUp = N3.frac (574768583331) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G001082F00LogY = N3.frac (50025538885) (2249048794437) := rfl
  have hBridge7 : q11EdgeS003G001082F00LogH0 = N3.frac (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164) (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339) := rfl
  have hBridge8 : q11EdgeS003G001082F00LogP6 = N3.frac (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625) (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1149537166661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149537166660 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2249048794437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249048794436 rfl
  have hInt15 : (0 : Int) * 2249048794437 ≤ (50025538885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50025538885 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G001082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50025538885 : Int) * (36429490815501931503417854884496213231457251240307774851221519966413179217002352650364451369562971276418241810293480172728164 : Int) * (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) = (1822404909351642235216836409927652498645516227137231070187607236828606390896625045647289671409763925044598839204169285642789284716657140 : Int) * 2249048794437 * 36423482192569687624920319763768010557710311417895466985603030691432824118723869711882896851216018989404928617995451972364339 := rfl
  have hBridge21 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0) = N3.frac (1822404909351642235216836409927652498645516227137231070187607236828606390896625045647289671409763925044598839204169285642789284716657140) (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1822404909351642235216836409927652498645516227137231070187607236828606390896625045647289671409763925044598839204169285642789284716657140 : Int) * (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) = (3644809818703284470433672819855304997291032454274462140375214473657212781793250091294579342819527850089197678408338571285578569433314280 : Int) * 1 * 81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) = N3.frac (3644809818703284470433672819855304997291032454274462140375214473657212781793250091294579342819527850089197678408338571285578569433314280) (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37669114529080305124427675392563333333066866656174439065097633273043860429297971892396873855106812822595512673184390795620452192189561791109656881095292546288597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50025538885 : Int) * (245641255064777905389642141847368960753413289678509119693169246190619385512953948846093634437698203650040534869242337187744140625 : Int) * (37669114529080305124427675392563333333066866656174439065097633273043860429297971892396873855106812822595512673184390795620452192189561791109656881095292546288597 : Int) = (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * 2249048794437 * 16748909415506897050385275625791944416389476940006414837398512212581507287831592153360132071944916241401734690728916544694545947747030166009019321681 := rfl
  have hBridge31 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) = N3.frac (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125) (37669114529080305124427675392563333333066866656174439065097633273043860429297971892396873855106812822595512673184390795620452192189561791109656881095292546288597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2249048794437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (50025538885 : Int) * (50025538885 : Int) * (5058220479758523082146969 : Int) = (2502554540734647043225 : Int) * 2249048794437 * 2249048794437 := rfl
  have hBridge36 : (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) = N3.frac (2502554540734647043225) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G001082F00LogY ^ 2) = (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogY) := pow_two q11EdgeS003G001082F00LogY
  have hBridge38 : (q11EdgeS003G001082F00LogY ^ 2) = N3.frac (2502554540734647043225) (5058220479758523082146969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5058220479758523082146969 - (2502554540734647043225 : Int) * 1) * (5058220479758523082146969 : Int) = (5055717925217788435103744 : Int) * 1 * 5058220479758523082146969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2)) = N3.frac (5055717925217788435103744) (5058220479758523082146969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37669114529080305124427675392563333333066866656174439065097633273043860429297971892396873855106812822595512673184390795620452192189561791109656881095292546288597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5058220479758523082146969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37650477734977035086894211910602517570274949496417657621195033109663753429745659673479413319432047362413497179434976642198735734672344193153116061047994997276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5055717925217788435103744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * 5058220479758523082146969 * (37650477734977035086894211910602517570274949496417657621195033109663753429745659673479413319432047362413497179434976642198735734672344193153116061047994997276672 : Int) = (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * 37669114529080305124427675392563333333066866656174439065097633273043860429297971892396873855106812822595512673184390795620452192189561791109656881095292546288597 * (5055717925217788435103744 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))) = N3.frac (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125) (37650477734977035086894211910602517570274949496417657621195033109663753429745659673479413319432047362413497179434976642198735734672344193153116061047994997276672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37650477734977035086894211910602517570274949496417657621195033109663753429745659673479413319432047362413497179434976642198735734672344193153116061047994997276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * (18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 : Int) = (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * 1 * 37650477734977035086894211910602517570274949496417657621195033109663753429745659673479413319432047362413497179434976642198735734672344193153116061047994997276672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2)))) = N3.frac (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125) (18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G001082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G001082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G001082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G001082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((574768583331 : Int) * 1099511627776 - (1149537166661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G001082F00LogUp - q11EdgeS003G001082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149537166661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1149537166661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1149537166661 : Int) = (1 : Int) * 1099511627776 * (1149537166661 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G001082F00LogUp - q11EdgeS003G001082F00LogDown) / q11EdgeS003G001082F00LogDown) = N3.frac (1) (1149537166661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (69025875847457897659306055169437948878837407410099038972190894034383547954533709401378924418958753497758078162297457177364348846899297687447379445254657495007232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3644809818703284470433672819855304997291032454274462140375214473657212781793250091294579342819527850089197678408338571285578569433314280 : Int) * 18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 - (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * 81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143) * (69025875847457897659306055169437948878837407410099038972190894034383547954533709401378924418958753497758078162297457177364348846899297687447379445254657495007232 : Int) = (3071188389071332163323576334580132798897709884452009625872330156986532073866109469409574042063288608766201262178437304876375733703779381425319557310295158532595 : Int) * 81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 * 18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) = N3.frac (3071188389071332163323576334580132798897709884452009625872330156986532073866109469409574042063288608766201262178437304876375733703779381425319557310295158532595) (69025875847457897659306055169437948878837407410099038972190894034383547954533709401378924418958753497758078162297457177364348846899297687447379445254657495007232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G001082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (69025875847457897659306055169437948878837407410099038972190894034383547954533709401378924418958753497758078162297457177364348846899297687447379445254657495007232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (32914102481583546476033237061232542457026199059533614622207114236060880639330725384416067323188187359694518166683891857797789023828171581004800531985596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3071188389071332163323576334580132798897709884452009625872330156986532073866109469409574042063288608766201262178437304876375733703779381425319557310295158532595 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 69025875847457897659306055169437948878837407410099038972190894034383547954533709401378924418958753497758078162297457177364348846899297687447379445254657495007232) * (32914102481583546476033237061232542457026199059533614622207114236060880639330725384416067323188187359694518166683891857797789023828171581004800531985596416000000000000000000000 : Int) = (69907408751063410847046887312222714178088405465957206623635752194173424453031445368620085160971706018130395111186488091018539261489888420293140484727922512655139365875162107791 : Int) * 69025875847457897659306055169437948878837407410099038972190894034383547954533709401378924418958753497758078162297457177364348846899297687447379445254657495007232 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogK : Rat) * L2.lo)) = N3.frac (69907408751063410847046887312222714178088405465957206623635752194173424453031445368620085160971706018130395111186488091018539261489888420293140484727922512655139365875162107791) (32914102481583546476033237061232542457026199059533614622207114236060880639330725384416067323188187359694518166683891857797789023828171581004800531985596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3644809818703284470433672819855304997291032454274462140375214473657212781793250091294579342819527850089197678408338571285578569433314280 : Int) * 18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 + (12288336157003250299958394043220241681111915419288027116037757394194968192213083439214557989914046596589751708927480929473776052266845703125 : Int) * 81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143) * (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 : Int) = (9213565167213996490241072399194469903292214322306874194601452610183932818151159070901011426418553661961324062313420939754101738707742724724381745080756081066535 : Int) * 81918188714396393431936723002886988777364263909501636131657630612020503628386176134405687696546610865583653784328711761994950468480382143 * 18825238867488517543447105955301258785137474748208828810597516554831876714872829836739706659716023681206748589717488321099367867336172096576558030523997498638336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) = N3.frac (9213565167213996490241072399194469903292214322306874194601452610183932818151159070901011426418553661961324062313420939754101738707742724724381745080756081066535) (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149537166661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9213565167213996490241072399194469903292214322306874194601452610183932818151159070901011426418553661961324062313420939754101738707742724724381745080756081066535 : Int) * 1149537166661 + (1 : Int) * 207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696) * (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 : Int) = (9213565167394136492276727461809774826038485313862815846349508997176041092709867053014479823861506944036489382406768802771511507325511094889764462583100987474471 : Int) * 207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 * 1149537166661 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogUp - q11EdgeS003G001082F00LogDown) / q11EdgeS003G001082F00LogDown)) = N3.frac (9213565167394136492276727461809774826038485313862815846349508997176041092709867053014479823861506944036489382406768802771511507325511094889764462583100987474471) (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G001082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98742307444750639428099711183697627371078597178600843866621342708182641917992176153248201969564562079083554500051675573393367071484514743014401595956789248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9213565167394136492276727461809774826038485313862815846349508997176041092709867053014479823861506944036489382406768802771511507325511094889764462583100987474471 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696) * (98742307444750639428099711183697627371078597178600843866621342708182641917992176153248201969564562079083554500051675573393367071484514743014401595956789248000000000000000000000 : Int) = (209722226253276129988215185548068984012746084812288757259442782473303266781536417886816146915325570182968558797973148006815596560292710068890516944770195794507486776961696534867 : Int) * 207077627542373692977918165508313846636512222230297116916572682103150643863601128204136773256876260493274234486892371532093046540697893062342138335763972485021696 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogUp - q11EdgeS003G001082F00LogDown) / q11EdgeS003G001082F00LogDown)) + ((q11EdgeS003G001082F00LogK : Rat) * L2.hi)) = N3.frac (209722226253276129988215185548068984012746084812288757259442782473303266781536417886816146915325570182968558797973148006815596560292710068890516944770195794507486776961696534867) (98742307444750639428099711183697627371078597178600843866621342708182641917992176153248201969564562079083554500051675573393367071484514743014401595956789248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32914102481583546476033237061232542457026199059533614622207114236060880639330725384416067323188187359694518166683891857797789023828171581004800531985596416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2335291045304 : Int) * 32914102481583546476033237061232542457026199059533614622207114236060880639330725384416067323188187359694518166683891857797789023828171581004800531985596416000000000000000000000 ≤ (69907408751063410847046887312222714178088405465957206623635752194173424453031445368620085160971706018130395111186488091018539261489888420293140484727922512655139365875162107791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23697372208054271083460877500503744854667390892164034409832183587341457027921095446764212748274929328844503717139696278763552873357180467585009375732213441535915945157581602816 rfl
  have hInt114 : (69907408751063410847046887312222714178088405465957206623635752194173424453031445368620085160971706018130395111186488091018539261489888420293140484727922512655139365875162107791 : Int) * 1099511627776 < ((2335291045304 : Int)+1) * 32914102481583546476033237061232542457026199059533614622207114236060880639330725384416067323188187359694518166683891857797789023828171581004800531985596416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9216730273529275392572359560728797602358808167369580212374930648719423611409629937651854574913258030850014449544195579034236150470991113419791156253382974464084054842418397183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogK : Rat) * L2.lo))) = N3.frac (2335291045304) 1099511627776 := root129_rdn_cert (2335291045304 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (98742307444750639428099711183697627371078597178600843866621342708182641917992176153248201969564562079083554500051675573393367071484514743014401595956789248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2335291045306 : Int)-1) * 98742307444750639428099711183697627371078597178600843866621342708182641917992176153248201969564562079083554500051675573393367071484514743014401595956789248000000000000000000000 < (209722226253276129988215185548068984012746084812288757259442782473303266781536417886816146915325570182968558797973148006815596560292710068890516944770195794507486776961696534867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66795051034124438973368206938451713202774451836817092341876701141036277226696376293792939523492170927607768206255081951305082537452034583397643695651505715950812654153909665791 rfl
  have hInt118 : (209722226253276129988215185548068984012746084812288757259442782473303266781536417886816146915325570182968558797973148006815596560292710068890516944770195794507486776961696534867 : Int) * 1099511627776 ≤ (2335291045306 : Int) * 98742307444750639428099711183697627371078597178600843866621342708182641917992176153248201969564562079083554500051675573393367071484514743014401595956789248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31947256410626200454731504245245914168304145341783751524744641567146364691295799859455262446072391151475786293796593622088284534032480159616757900305283532049187345846090334208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogUp - q11EdgeS003G001082F00LogDown) / q11EdgeS003G001082F00LogDown)) + ((q11EdgeS003G001082F00LogK : Rat) * L2.hi))) = N3.frac (2335291045306) 1099511627776 := root129_rup_cert (2335291045306 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G001082F00LogPositive.lo = N3.frac (291911380663) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G001082F00LogPositive.hi = N3.frac (1167645522653) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2335291045304 : Int) * 137438953472 = (291911380663 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogK : Rat) * L2.lo))) = q11EdgeS003G001082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2335291045306 : Int) * 549755813888 = (1167645522653 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082F00LogY * q11EdgeS003G001082F00LogP6) / ((1 : Rat) - (q11EdgeS003G001082F00LogY ^ 2))))) + ((q11EdgeS003G001082F00LogUp - q11EdgeS003G001082F00LogDown) / q11EdgeS003G001082F00LogDown)) + ((q11EdgeS003G001082F00LogK : Rat) * L2.hi))) = q11EdgeS003G001082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G001082F00LogValue : QI := ⟨((291911380663 : Rat) / 137438953472), ((1167645522653 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082F00LogValue_exact : logI q11EdgeS003G001082F00LogArgument = q11EdgeS003G001082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082F00LogArgument q11EdgeS003G001082F00LogK q11EdgeS003G001082F00LogPositive q11EdgeS003G001082F00LogValue q11EdgeS003G001082F00LogK_exact q11EdgeS003G001082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00LogArgument = N3.frac (212768422992238383137343391954507133541604921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (212768422992238383137343391954507133541604921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212768422992238383137343391954507133541604920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F00LogPositive.lo = N3.frac (291911380663) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G001082F00LogPositive.hi = N3.frac (1167645522653) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G001082F00LogValue.lo = N3.frac (291911380663) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G001082F00LogValue.hi = N3.frac (1167645522653) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (291911380663 : Int) * 137438953472 = (291911380663 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G001082F00LogPositive.lo = q11EdgeS003G001082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1167645522653 : Int) * 549755813888 = (1167645522653 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G001082F00LogPositive.hi = q11EdgeS003G001082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082F00AtanMagnitude : Rat := ((14547277126316863544661 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082F00AtanReduced : Rat := ((1070117377850000000000 : Rat) / 14547277126316863544661)
def q11EdgeS003G001082F00AtanRatio : Rat := ((1070117377850000000000 : Rat) / 14547277126316863544661)
def q11EdgeS003G001082F00AtanDown : Rat := ((20220390555 : Rat) / 274877906944)
def q11EdgeS003G001082F00AtanUp : Rat := ((80881562221 : Rat) / 1099511627776)
def q11EdgeS003G001082F00AtanIndex : Nat := 0
theorem q11EdgeS003G001082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082F00AtanArgument = q11EdgeS003G001082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082F00AtanArgument = N3.frac (14547277126316863544661) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (14547277126316863544661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547277126316863544661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082F00AtanMagnitude = N3.frac (14547277126316863544661) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14547277126316863544661 : Int) * 1070117377850000000000 = (14547277126316863544661 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082F00AtanArgument = q11EdgeS003G001082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082F00AtanMagnitude = q11EdgeS003G001082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G001082F00AtanMagnitude = N3.frac (14547277126316863544661) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (14547277126316863544661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13477159748466863544660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (14547277126316863544661 : Int) = (1070117377850000000000 : Int) * 1 * (14547277126316863544661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082F00AtanMagnitude) = N3.frac (1070117377850000000000) (14547277126316863544661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082F00AtanReduced = N3.frac (1070117377850000000000) (14547277126316863544661) := rfl
  have hInt14 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 14547277126316863544661 = (1070117377850000000000 : Int) * 14547277126316863544661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082F00AtanMagnitude) = q11EdgeS003G001082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082F00AtanIndex_exact : atIdx q11EdgeS003G001082F00AtanReduced = q11EdgeS003G001082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G001082F00AtanReduced = N3.frac (1070117377850000000000) (14547277126316863544661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14547277126316863544661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14547277126316863544660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 14547277126316863544661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5986338103516863544660 rfl
  have hBridge13 : q11EdgeS003G001082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082F00AtanIndex]
theorem q11EdgeS003G001082F00AtanRatio_exact : (q11EdgeS003G001082F00AtanReduced - (q11EdgeS003G001082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082F00AtanReduced * ((q11EdgeS003G001082F00AtanIndex : Rat) / 4)) = q11EdgeS003G001082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G001082F00AtanReduced = N3.frac (1070117377850000000000) (14547277126316863544661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 14547277126316863544661) * (14547277126316863544661 : Int) = (1070117377850000000000 : Int) * 14547277126316863544661 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082F00AtanReduced - ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (14547277126316863544661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14547277126316863544661 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082F00AtanReduced * ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082F00AtanReduced * ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (14547277126316863544661 : Int) = (1070117377850000000000 : Int) * 14547277126316863544661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F00AtanReduced - ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F00AtanReduced * ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (14547277126316863544661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082F00AtanRatio = N3.frac (1070117377850000000000) (14547277126316863544661) := rfl
  have hInt35 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14547277126316863544661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 14547277126316863544661 = (1070117377850000000000 : Int) * 14547277126316863544661 := rfl
  have hBridge38 : ((q11EdgeS003G001082F00AtanReduced - ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082F00AtanReduced * ((q11EdgeS003G001082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082F00AtanDown_exact : rdn q11EdgeS003G001082F00AtanRatio = q11EdgeS003G001082F00AtanDown := by
  have hBridge1 : q11EdgeS003G001082F00AtanRatio = N3.frac (1070117377850000000000) (14547277126316863544661) := rfl
  have hInt2 : 0 < (14547277126316863544661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80881562220 : Int) * 14547277126316863544661 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7458148938851579692580 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((80881562220 : Int)+1) * 14547277126316863544661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7089128187465283852080 rfl
  have hBridge5 : (rdn q11EdgeS003G001082F00AtanRatio) = N3.frac (80881562220) 1099511627776 := root129_rdn_cert (80881562220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80881562220 : Int) * 274877906944 = (20220390555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082F00AtanRatio) = q11EdgeS003G001082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082F00AtanUp_exact : rup q11EdgeS003G001082F00AtanRatio = q11EdgeS003G001082F00AtanUp := by
  have hBridge1 : q11EdgeS003G001082F00AtanRatio = N3.frac (1070117377850000000000) (14547277126316863544661) := rfl
  have hInt2 : 0 < (14547277126316863544661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80881562221 : Int)-1) * 14547277126316863544661 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7458148938851579692579 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (80881562221 : Int) * 14547277126316863544661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7089128187465283852081 rfl
  have hBridge5 : (rup q11EdgeS003G001082F00AtanRatio) = N3.frac (80881562221) 1099511627776 := root129_rup_cert (80881562221 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082F00AtanUp = N3.frac (80881562221) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80881562221 : Int) * 1099511627776 = (80881562221 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082F00AtanRatio) = q11EdgeS003G001082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082F00AtanH0 : Rat := ((189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS003G001082F00AtanH1 : Rat := ((2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077 : Rat) / (231 * 2 ^ 304))
def q11EdgeS003G001082F00AtanH2 : Rat := ((33086811122799408369427027757507186054364682410103314900688661781215237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G001082F00AtanH3 : Rat := ((62535762702989614951945813412176613887373876631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G001082F00AtanH4 : Rat := ((827456723237286958738271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G001082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082F00AtanP1 : Rat := ((408864194196733208025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G001082F00AtanP2 : Rat := ((167169929296143965103055868839807924400625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G001082F00AtanP3 : Rat := ((68349798435592766075567897267125612932533521513401631565015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G001082F00AtanP4 : Rat := ((27945785260877772327813902620927978431481546854420365866296928121085875265500390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G001082F00AtanP5 : Rat := ((11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G001082F00AtanP6 : Rat := ((4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G001082F00AtanH6_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 6 0 = q11EdgeS003G001082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082F00AtanH5_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 5 1 = q11EdgeS003G001082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-408864194196733208025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH6)) = q11EdgeS003G001082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F00AtanDown ^ 2) 5 0 q11EdgeS003G001082F00AtanH6 q11EdgeS003G001082F00AtanH5 q11EdgeS003G001082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_062ec1a75204b422 : q11EdgeS003G001082F00AtanH4 = N3.frac (827456723237286958738271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanH4_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 4 2 = q11EdgeS003G001082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH4 = N3.frac (827456723237286958738271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_062ec1a75204b422
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-408864194196733208025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-408864194196733208025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH5) = N3.frac (-408864194196733208025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-408864194196733208025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827456723237286958738271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH5)) = N3.frac (827456723237286958738271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827456723237286958738271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827456723237286958738271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH5)) = q11EdgeS003G001082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F00AtanDown ^ 2) 4 1 q11EdgeS003G001082F00AtanH5 q11EdgeS003G001082F00AtanH4 q11EdgeS003G001082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9175e29d19c5b94 : q11EdgeS003G001082F00AtanH3 = N3.frac (62535762702989614951945813412176613887373876631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanH3_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 3 3 = q11EdgeS003G001082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH3 = N3.frac (62535762702989614951945813412176613887373876631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d9175e29d19c5b94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F00AtanH4 = N3.frac (827456723237286958738271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_062ec1a75204b422
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-408864194196733208025 : Int) * (827456723237286958738271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-37590825153231402088395606228738873352424975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH4) = N3.frac (-37590825153231402088395606228738873352424975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-37590825153231402088395606228738873352424975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62535762702989614951945813412176613887373876631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH4)) = N3.frac (62535762702989614951945813412176613887373876631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62535762702989614951945813412176613887373876631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62535762702989614951945813412176613887373876631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH4)) = q11EdgeS003G001082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F00AtanDown ^ 2) 3 2 q11EdgeS003G001082F00AtanH4 q11EdgeS003G001082F00AtanH3 q11EdgeS003G001082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ca639fdcb3050e9 : q11EdgeS003G001082F00AtanH2 = N3.frac (33086811122799408369427027757507186054364682410103314900688661781215237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanH2_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 2 4 = q11EdgeS003G001082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH2 = N3.frac (33086811122799408369427027757507186054364682410103314900688661781215237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7ca639fdcb3050e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F00AtanH3 = N3.frac (62535762702989614951945813412176613887373876631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d9175e29d19c5b94
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-408864194196733208025 : Int) * (62535762702989614951945813412176613887373876631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-25568634226035971520546965940199787111255903693334079206197209163775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH3) = N3.frac (-25568634226035971520546965940199787111255903693334079206197209163775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-25568634226035971520546965940199787111255903693334079206197209163775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33086811122799408369427027757507186054364682410103314900688661781215237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH3)) = N3.frac (33086811122799408369427027757507186054364682410103314900688661781215237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33086811122799408369427027757507186054364682410103314900688661781215237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33086811122799408369427027757507186054364682410103314900688661781215237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH3)) = q11EdgeS003G001082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F00AtanDown ^ 2) 2 3 q11EdgeS003G001082F00AtanH3 q11EdgeS003G001082F00AtanH2 q11EdgeS003G001082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7e68c60d4acd8ad : q11EdgeS003G001082F00AtanH1 = N3.frac (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanH1_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 1 5 = q11EdgeS003G001082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH1 = N3.frac (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d7e68c60d4acd8ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F00AtanH2 = N3.frac (33086811122799408369427027757507186054364682410103314900688661781215237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7ca639fdcb3050e9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-408864194196733208025 : Int) * (33086811122799408369427027757507186054364682410103314900688661781215237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-2705602473652577924429643154595643315440193309027715065479634711242887386097332451604135385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH2) = N3.frac (-2705602473652577924429643154595643315440193309027715065479634711242887386097332451604135385) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-2705602473652577924429643154595643315440193309027715065479634711242887386097332451604135385 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH2)) = N3.frac (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH2)) = q11EdgeS003G001082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F00AtanDown ^ 2) 1 4 q11EdgeS003G001082F00AtanH2 q11EdgeS003G001082F00AtanH1 q11EdgeS003G001082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41e372ddff260fa5 : q11EdgeS003G001082F00AtanH0 = N3.frac (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanH0_exact : hsum (-q11EdgeS003G001082F00AtanDown ^ 2) 0 6 = q11EdgeS003G001082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge8 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (-408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082F00AtanH0 = N3.frac (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_41e372ddff260fa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082F00AtanH1 = N3.frac (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d7e68c60d4acd8ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-408864194196733208025 : Int) * (2501511515423129124509436158656566964469088481069350315587286129470869099150138824663133161077 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-340926163342442214597049239450708134870373264293448047571529716687173167619305723064882624506166984554812424680975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH1) = N3.frac (-340926163342442214597049239450708134870373264293448047571529716687173167619305723064882624506166984554812424680975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-340926163342442214597049239450708134870373264293448047571529716687173167619305723064882624506166984554812424680975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH1)) = N3.frac (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082F00AtanDown ^ 2)) * q11EdgeS003G001082F00AtanH1)) = q11EdgeS003G001082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082F00AtanDown ^ 2) 0 5 q11EdgeS003G001082F00AtanH1 q11EdgeS003G001082F00AtanH0 q11EdgeS003G001082F00AtanH1_exact hBridge33
theorem q11EdgeS003G001082F00AtanP0_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b211b6e8c8c76b62 : q11EdgeS003G001082F00AtanP1 = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanP1_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP1 = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b211b6e8c8c76b62
  have hBridge2 : q11EdgeS003G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge10 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (408864194196733208025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00AtanP0 * (q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408864194196733208025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (408864194196733208025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F00AtanP0 * (q11EdgeS003G001082F00AtanDown ^ 2)) = q11EdgeS003G001082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00AtanDown ^ 2) 0 q11EdgeS003G001082F00AtanP0 q11EdgeS003G001082F00AtanP1 q11EdgeS003G001082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66ae4349c49cd3c6 : q11EdgeS003G001082F00AtanP2 = N3.frac (167169929296143965103055868839807924400625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanP2_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP2 = N3.frac (167169929296143965103055868839807924400625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_66ae4349c49cd3c6
  have hBridge2 : q11EdgeS003G001082F00AtanP1 = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b211b6e8c8c76b62
  have hBridge3 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge10 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408864194196733208025 : Int) * (408864194196733208025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (167169929296143965103055868839807924400625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00AtanP1 * (q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (167169929296143965103055868839807924400625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167169929296143965103055868839807924400625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (167169929296143965103055868839807924400625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F00AtanP1 * (q11EdgeS003G001082F00AtanDown ^ 2)) = q11EdgeS003G001082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00AtanDown ^ 2) 1 q11EdgeS003G001082F00AtanP1 q11EdgeS003G001082F00AtanP2 q11EdgeS003G001082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0daaead726dd2f1 : q11EdgeS003G001082F00AtanP3 = N3.frac (68349798435592766075567897267125612932533521513401631565015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanP3_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP3 = N3.frac (68349798435592766075567897267125612932533521513401631565015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0daaead726dd2f1
  have hBridge2 : q11EdgeS003G001082F00AtanP2 = N3.frac (167169929296143965103055868839807924400625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_66ae4349c49cd3c6
  have hBridge3 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge10 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167169929296143965103055868839807924400625 : Int) * (408864194196733208025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (68349798435592766075567897267125612932533521513401631565015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00AtanP2 * (q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (68349798435592766075567897267125612932533521513401631565015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68349798435592766075567897267125612932533521513401631565015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (68349798435592766075567897267125612932533521513401631565015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F00AtanP2 * (q11EdgeS003G001082F00AtanDown ^ 2)) = q11EdgeS003G001082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00AtanDown ^ 2) 2 q11EdgeS003G001082F00AtanP2 q11EdgeS003G001082F00AtanP3 q11EdgeS003G001082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c206d5282041ffd5 : q11EdgeS003G001082F00AtanP4 = N3.frac (27945785260877772327813902620927978431481546854420365866296928121085875265500390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanP4_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP4 = N3.frac (27945785260877772327813902620927978431481546854420365866296928121085875265500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c206d5282041ffd5
  have hBridge2 : q11EdgeS003G001082F00AtanP3 = N3.frac (68349798435592766075567897267125612932533521513401631565015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0daaead726dd2f1
  have hBridge3 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge10 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68349798435592766075567897267125612932533521513401631565015625 : Int) * (408864194196733208025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (27945785260877772327813902620927978431481546854420365866296928121085875265500390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00AtanP3 * (q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (27945785260877772327813902620927978431481546854420365866296928121085875265500390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27945785260877772327813902620927978431481546854420365866296928121085875265500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (27945785260877772327813902620927978431481546854420365866296928121085875265500390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F00AtanP3 * (q11EdgeS003G001082F00AtanDown ^ 2)) = q11EdgeS003G001082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00AtanDown ^ 2) 3 q11EdgeS003G001082F00AtanP3 q11EdgeS003G001082F00AtanP4 q11EdgeS003G001082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c392558e9fd63dbe : q11EdgeS003G001082F00AtanP5 = N3.frac (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanP5_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP5 = N3.frac (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c392558e9fd63dbe
  have hBridge2 : q11EdgeS003G001082F00AtanP4 = N3.frac (27945785260877772327813902620927978431481546854420365866296928121085875265500390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c206d5282041ffd5
  have hBridge3 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge10 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27945785260877772327813902620927978431481546854420365866296928121085875265500390625 : Int) * (408864194196733208025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00AtanP4 * (q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F00AtanP4 * (q11EdgeS003G001082F00AtanDown ^ 2)) = q11EdgeS003G001082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00AtanDown ^ 2) 4 q11EdgeS003G001082F00AtanP4 q11EdgeS003G001082F00AtanP5 q11EdgeS003G001082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d2b7b8fc8604ae53 : q11EdgeS003G001082F00AtanP6 = N3.frac (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanP6_exact : (q11EdgeS003G001082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G001082F00AtanP6 = N3.frac (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2b7b8fc8604ae53
  have hBridge2 : q11EdgeS003G001082F00AtanP5 = N3.frac (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c392558e9fd63dbe
  have hBridge3 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20220390555 : Int) * (20220390555 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (408864194196733208025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082F00AtanDown ^ 2) = (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanDown) := pow_two q11EdgeS003G001082F00AtanDown
  have hBridge10 : (q11EdgeS003G001082F00AtanDown ^ 2) = N3.frac (408864194196733208025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11426030971883734100477380754566606431247203579809190593368071509674513691677413107072671704546884765625 : Int) * (408864194196733208025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082F00AtanP5 * (q11EdgeS003G001082F00AtanDown ^ 2)) = N3.frac (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082F00AtanP5 * (q11EdgeS003G001082F00AtanDown ^ 2)) = q11EdgeS003G001082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082F00AtanDown ^ 2) 5 q11EdgeS003G001082F00AtanP5 q11EdgeS003G001082F00AtanP6 q11EdgeS003G001082F00AtanP5_exact hBridge19
def q11EdgeS003G001082F00AtanSeries : QI := ⟨((3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Rat) / (1001 * 2 ^ 494)), ((3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS003G001082F00AtanShifted : QI := ⟨((3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Rat) / (1001 * 2 ^ 494)), ((3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS003G001082F00AtanPositive : QI := ⟨((7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS003G001082F00AtanValue : QI := ⟨((823186341417 : Rat) / 549755813888), ((411593170709 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e48d9601c17e102b : q11EdgeS003G001082F00AtanSeries.lo = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ff6c6ec890fcbd8 : q11EdgeS003G001082F00AtanSeries.hi = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanSeries_exact : atser q11EdgeS003G001082F00AtanRatio = q11EdgeS003G001082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082F00AtanRatio q11EdgeS003G001082F00AtanDown q11EdgeS003G001082F00AtanUp q11EdgeS003G001082F00AtanH0 q11EdgeS003G001082F00AtanP6 q11EdgeS003G001082F00AtanSeries
    q11EdgeS003G001082F00AtanDown_exact q11EdgeS003G001082F00AtanUp_exact q11EdgeS003G001082F00AtanH0_exact q11EdgeS003G001082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00AtanDown = N3.frac (20220390555) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G001082F00AtanUp = N3.frac (80881562221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082F00AtanH0 = N3.frac (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_41e372ddff260fa5
  have hBridge7 : q11EdgeS003G001082F00AtanP6 = N3.frac (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2b7b8fc8604ae53
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20220390555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20220390555 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (20220390555 : Int) * (189281228656805988994495831242490433302075871974821514041929632291245362857711020344366273727127489536827084778670577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (3827340368170875156331737453042527472219152423573070140344233810756520744315607724690636648732553336711319709726814800627200235 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanH0) = N3.frac (3827340368170875156331737453042527472219152423573070140344233810756520744315607724690636648732553336711319709726814800627200235) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20220390555 : Int) * (4671694946186159332793694884349990157622387958169458347815944485949387240595521920173786839893757696151298150211406494140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) = N3.frac (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) / (13 : Rat)) = N3.frac (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3827340368170875156331737453042527472219152423573070140344233810756520744315607724690636648732553336711319709726814800627200235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanH0) - ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) / (13 : Rat))) = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3827340368170875156331737453042527472219152423573070140344233810756520744315607724690636648732553336711319709726814800627200235 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (94463496365703849444546729803062358297530694725915450665643428762095319967775204009977503375971035322716268967523695127386756591796875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3759413605622301887289641532309461861177724639358366703101973568121003224788110539107908715824908626583302193550949766034349246307115943045182903419855 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanH0) + ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) / (13 : Rat))) = N3.frac (3759413605622301887289641532309461861177724639358366703101973568121003224788110539107908715824908626583302193550949766034349246307115943045182903419855) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80881562221 : Int) * 274877906944 - (20220390555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G001082F00AtanUp - q11EdgeS003G001082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((3759413605622301887289641532309461861177724639358366703101973568121003224788110539107908715824908626583302193550949766034349246307115943045182903419855 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanH0) + ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F00AtanUp - q11EdgeS003G001082F00AtanDown)) = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082F00AtanSeries.lo = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e48d9601c17e102b
  have hBridge52 : q11EdgeS003G001082F00AtanSeries.hi = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ff6c6ec890fcbd8
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanH0) - ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) / (13 : Rat))) = q11EdgeS003G001082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanH0) + ((q11EdgeS003G001082F00AtanDown * q11EdgeS003G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G001082F00AtanUp - q11EdgeS003G001082F00AtanDown)) = q11EdgeS003G001082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fbd601896a7bf70c : q11EdgeS003G001082F00AtanShifted.lo = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e412131861d2789 : q11EdgeS003G001082F00AtanShifted.hi = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanShifted_exact : atanS q11EdgeS003G001082F00AtanReduced = q11EdgeS003G001082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082F00AtanReduced q11EdgeS003G001082F00AtanRatio q11EdgeS003G001082F00AtanIndex q11EdgeS003G001082F00AtanSeries q11EdgeS003G001082F00AtanShifted
    q11EdgeS003G001082F00AtanIndex_exact q11EdgeS003G001082F00AtanRatio_exact q11EdgeS003G001082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00AtanSeries.lo = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e48d9601c17e102b
  have hBridge5 : q11EdgeS003G001082F00AtanSeries.hi = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ff6c6ec890fcbd8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082F00AtanSeries.lo) = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082F00AtanSeries.hi) = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082F00AtanShifted.lo = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbd601896a7bf70c
  have hBridge17 : q11EdgeS003G001082F00AtanShifted.hi = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e412131861d2789
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082F00AtanSeries.lo) = q11EdgeS003G001082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082F00AtanSeries.hi) = q11EdgeS003G001082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67c046e554603878 : q11EdgeS003G001082F00AtanPositive.lo = N3.frac (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_147f5037e9d988ea : q11EdgeS003G001082F00AtanPositive.hi = N3.frac (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082F00AtanPositive_exact : atanP q11EdgeS003G001082F00AtanMagnitude = q11EdgeS003G001082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082F00AtanMagnitude q11EdgeS003G001082F00AtanReduced q11EdgeS003G001082F00AtanShifted q11EdgeS003G001082F00AtanPositive
    q11EdgeS003G001082F00AtanReduced_exact q11EdgeS003G001082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00AtanMagnitude = N3.frac (14547277126316863544661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (14547277126316863544661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13477159748466863544660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082F00AtanShifted.lo = N3.frac (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbd601896a7bf70c
  have hBridge24 : q11EdgeS003G001082F00AtanShifted.hi = N3.frac (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e412131861d2789
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (3759413605668866083322915292145613741606261761847198383233045912334876612908419014461605440384877730056228742615034456218533082730249903763918472741839 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F00AtanShifted.hi) = N3.frac (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (3759413605622287339911201213916647400981334967755188883374985777141600715700081176428633678443491090047782294011510067728928247658066325484667766701105 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F00AtanShifted.lo) = N3.frac (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082F00AtanPositive.lo = N3.frac (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_67c046e554603878
  have hBridge46 : q11EdgeS003G001082F00AtanPositive.hi = N3.frac (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_147f5037e9d988ea
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082F00AtanShifted.hi) = q11EdgeS003G001082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082F00AtanShifted.lo) = q11EdgeS003G001082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082F00AtanValue_exact : atanI q11EdgeS003G001082F00AtanArgument = q11EdgeS003G001082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082F00AtanArgument q11EdgeS003G001082F00AtanMagnitude q11EdgeS003G001082F00AtanPositive q11EdgeS003G001082F00AtanValue
    q11EdgeS003G001082F00AtanMagnitude_exact q11EdgeS003G001082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00AtanArgument = N3.frac (14547277126316863544661) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (14547277126316863544661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547277126316863544661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082F00AtanPositive.lo = N3.frac (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_67c046e554603878
  have hBridge10 : q11EdgeS003G001082F00AtanPositive.hi = N3.frac (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_147f5037e9d988ea
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1646372682834 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1022337028053599047576376358246213099368789588423496819760357732708827538681703616404861757576283665215594108083704225711055430624553136452178973485709442032894738432 rfl
  have hInt13 : (7311059984905144737156221940692087577232661984536360841167193354474230835724895853613371180451261522117748177092844635585709309456553764847614782329720030938083900257 : Int) * 1099511627776 < ((1646372682834 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3860272813925007551818903058977161075716127194088434620880292449455230446566086048814554506746459245926572701373370820411356168836333697284690504914290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS003G001082F00AtanPositive.lo) = N3.frac (1646372682834) 1099511627776 := root129_rdn_cert (1646372682834 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1646372682836 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1023862458085574053227837293082360774874272085441782183988125811860345249091025364337830284160567428092486879349660913742985682747240409841696006518469607343075098623 rfl
  have hInt17 : (7311059984909586832308857844347339491285940146500942363136869583970255677827270727566581508099266621872873430774261014754152538206005084967223985602210431598467466399 : Int) * 1099511627776 ≤ (1646372682836 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3858747383893032546167442124141013400210644697070149256652524370303712736156764300881585980162175483049679930107414132379425916713646423895173471881530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS003G001082F00AtanPositive.hi) = N3.frac (1646372682836) 1099511627776 := root129_rup_cert (1646372682836 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082F00AtanValue.lo = N3.frac (823186341417) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082F00AtanValue.hi = N3.frac (411593170709) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646372682834 : Int) * 549755813888 = (823186341417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082F00AtanPositive.lo) = q11EdgeS003G001082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646372682836 : Int) * 274877906944 = (411593170709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082F00AtanPositive.hi) = q11EdgeS003G001082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082F00 : EV := ⟨⟨((545827253991 : Rat) / 1099511627776), ((545827253995 : Rat) / 1099511627776)⟩, ⟨((291911380663 : Rat) / 274877906944), ((1167645522653 : Rat) / 1099511627776)⟩, ⟨((823186341417 : Rat) / 549755813888), ((411593170709 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G001082F00AtU_exact : edge q11EdgeS003G001082F00U q11EdgeS003G001082Y = q11EdgeS003G001082F00 := by
  refine q11Edge082_exact q11EdgeS003G001082F00U q11EdgeS003G001082Y q11EdgeS003G001082F00LogArgument q11EdgeS003G001082F00AtanArgument q11EdgeS003G001082F00LogValue q11EdgeS003G001082F00AtanValue q11EdgeS003G001082F00
    q11EdgeS003G001082F00LogArgument_exact q11EdgeS003G001082F00AtanArgument_exact q11EdgeS003G001082F00LogValue_exact q11EdgeS003G001082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082F00U = N3.frac (14547277126316863544661) (5043673888841805445000) := rfl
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
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (14547277126316863544661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547277126316863544661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082F00LogValue.lo = N3.frac (291911380663) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G001082F00LogValue.hi = N3.frac (1167645522653) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (291911380663 : Int) * (274877906944 : Int) = (291911380663 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) = N3.frac (291911380663) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1167645522653 : Int) * (1099511627776 : Int) = (1167645522653 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) = N3.frac (1167645522653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082F00AtanValue.lo = N3.frac (823186341417) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082F00AtanValue.hi = N3.frac (411593170709) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((291911380663 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17033473719 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) - (1 : Rat)) = N3.frac (17033473719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14547277126316863544661 : Int) * (17033473719 : Int) * (1386394521872940397047662510080000 : Int) = (247790662614128138454492326264259 : Int) * 5043673888841805445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) - (1 : Rat))) = N3.frac (247790662614128138454492326264259) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (823186341417 : Int) * (4332482880852938740773945344 : Int) = (1376415639311085770958515625 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.lo) = N3.frac (1376415639311085770958515625) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386394521872940397047662510080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((247790662614128138454492326264259 : Int) * 4332482880852938740773945344 + (1376415639311085770958515625 : Int) * 1386394521872940397047662510080000) * (1386394521872940397047662510080000 : Int) = (688243667193675585161217326264259 : Int) * 1386394521872940397047662510080000 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.lo)) = N3.frac (688243667193675585161217326264259) (1386394521872940397047662510080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1167645522653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68133894877 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) - (1 : Rat)) = N3.frac (68133894877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14547277126316863544661 : Int) * (68133894877 : Int) * (5545578087491761588190650040320000 : Int) = (991162650471059830944286168601697 : Int) * 5043673888841805445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) - (1 : Rat))) = N3.frac (991162650471059830944286168601697) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166241440426469370386972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (411593170709 : Int) * (2166241440426469370386972672 : Int) = (688207819656378914680703125 : Int) * 1008734777768361089 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.hi) = N3.frac (688207819656378914680703125) (2166241440426469370386972672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166241440426469370386972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((991162650471059830944286168601697 : Int) * 2166241440426469370386972672 + (688207819656378914680703125 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (2752974668791389852526886168601697 : Int) * 5545578087491761588190650040320000 * 2166241440426469370386972672 := rfl
  have hBridge77 : ((q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.hi)) = N3.frac (2752974668791389852526886168601697) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386394521872940397047662510080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (545827253991 : Int) * 1386394521872940397047662510080000 ≤ (688243667193675585161217326264259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569409363740502364225132491177984 rfl
  have hInt80 : (688243667193675585161217326264259 : Int) * 1099511627776 < ((545827253991 : Int)+1) * 1386394521872940397047662510080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816985158132438032822530018902015 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.lo))) = N3.frac (545827253991) 1099511627776 := root129_rdn_cert (545827253991 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((545827253995 : Int)-1) * 5545578087491761588190650040320000 < (2752974668791389852526886168601697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3989016545414427590200869227855871 rfl
  have hInt84 : (2752974668791389852526886168601697 : Int) * 1099511627776 ≤ (545827253995 : Int) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556561542077333997989780812464128 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.hi))) = N3.frac (545827253995) 1099511627776 := root129_rup_cert (545827253995 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082F00.g.lo = N3.frac (545827253991) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (545827253991 : Int) * 1099511627776 = (545827253991 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.lo))) = q11EdgeS003G001082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082F00.g.hi = N3.frac (545827253995) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (545827253995 : Int) * 1099511627776 = (545827253995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082F00AtanValue.hi))) = q11EdgeS003G001082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082F00.l.lo = N3.frac (291911380663) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (291911380663 : Int) * 274877906944 = (291911380663 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.lo) = q11EdgeS003G001082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082F00.l.hi = N3.frac (1167645522653) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1167645522653 : Int) * 1099511627776 = (1167645522653 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082F00LogValue.hi) = q11EdgeS003G001082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082F00.a.lo = N3.frac (823186341417) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823186341417 : Int) * 549755813888 = (823186341417 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082F00AtanValue.lo = q11EdgeS003G001082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082F00.a.hi = N3.frac (411593170709) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411593170709 : Int) * 274877906944 = (411593170709 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G001082F00AtanValue.hi = q11EdgeS003G001082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082F00_exact : edge (q11EdgeS003G001082X + frequencyEdge 0) q11EdgeS003G001082Y = q11EdgeS003G001082F00 := by
  rw [q11EdgeS003G001082F00U_exact]
  exact q11EdgeS003G001082F00AtU_exact

end Li2Lean.P0.Q11Data
end
