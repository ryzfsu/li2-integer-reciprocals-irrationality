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
def q11EdgeS003G022082F02U : Rat := ((24774397017896331478229 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082F02LogArgument : Rat := ((616475561204806663677665386204650184300976441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082F02AtanArgument : Rat := ((24774397017896331478229 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082F02U_exact : q11EdgeS003G022082X + frequencyEdge 2 = q11EdgeS003G022082F02U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 2 + (5 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (24774397017896331478229 : Int) * 5103156446461967605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G022082X + frequencyEdge 2) = N3.frac (24774397017896331478229) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082F02U = N3.frac (24774397017896331478229) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24774397017896331478229 : Int) * 5103156446461967605000 = (24774397017896331478229 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X + frequencyEdge 2) = q11EdgeS003G022082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082F02LogArgument_exact : q11EdgeS003G022082F02U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082F02LogArgument := by
  have hBridge1 : q11EdgeS003G022082F02U = N3.frac (24774397017896331478229) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24774397017896331478229 : Int) * (24774397017896331478229 : Int) * (26042205717066336838811277728069436025000000 : Int) = (613770747600350642090762886204650184300976441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082F02U * q11EdgeS003G022082F02U) = N3.frac (613770747600350642090762886204650184300976441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02U ^ 2) = (q11EdgeS003G022082F02U * q11EdgeS003G022082F02U) := pow_two q11EdgeS003G022082F02U
  have hBridge8 : (q11EdgeS003G022082F02U ^ 2) = N3.frac (613770747600350642090762886204650184300976441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((613770747600350642090762886204650184300976441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (616475561204806663677665386204650184300976441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082F02U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (616475561204806663677665386204650184300976441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082F02LogArgument = N3.frac (616475561204806663677665386204650184300976441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (616475561204806663677665386204650184300976441 : Int) * 26042205717066336838811277728069436025000000 = (616475561204806663677665386204650184300976441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082F02U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082F02AtanArgument_exact : q11EdgeS003G022082F02U / q11EdgeS003G022082Y = q11EdgeS003G022082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G022082F02U = N3.frac (24774397017896331478229) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24774397017896331478229 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (24774397017896331478229 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082F02U / q11EdgeS003G022082Y) = N3.frac (24774397017896331478229) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082F02AtanArgument = N3.frac (24774397017896331478229) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24774397017896331478229 : Int) * 1644631753450000000000 = (24774397017896331478229 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082F02U / q11EdgeS003G022082Y) = q11EdgeS003G022082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082F02LogK : Int := 5
def q11EdgeS003G022082F02LogDown : Rat := ((101671202621 : Rat) / 137438953472)
def q11EdgeS003G022082F02LogUp : Rat := ((813369620969 : Rat) / 1099511627776)
def q11EdgeS003G022082F02LogY : Rat := ((-35767750851 : Rat) / 239110156093)
theorem q11EdgeS003G022082F02LogK_exact : logRed q11EdgeS003G022082F02LogArgument = q11EdgeS003G022082F02LogK := by
  have hBridge1 : q11EdgeS003G022082F02LogArgument = N3.frac (616475561204806663677665386204650184300976441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10806535718629429832831801381125877396326839 : Int) * 616475561204806663677665386204650184300976441 + (255814167363559980074367482273286532482411619 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082F02LogArgument.num = (616475561204806663677665386204650184300976441 : Int) ∧ q11EdgeS003G022082F02LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (-10806535718629429832831801381125877396326839) (255814167363559980074367482273286532482411619) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 616475561204806663677665386204650184300976441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (616475561204806663677665386204650184300976441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 616475561204806663677665386204650184300976441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (416675291473061389420980443649110976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (616475561204806663677665386204650184300976441 : Int) * 1 * (416675291473061389420980443649110976400000000 : Int) = (616475561204806663677665386204650184300976441 : Int) * 26042205717066336838811277728069436025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082F02LogArgument / pow2z (4 : Int)) = N3.frac (616475561204806663677665386204650184300976441) (416675291473061389420980443649110976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (416675291473061389420980443649110976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416675291473061389420980443649110976399999999 rfl
  have hInt41 : (4 : Int) * 416675291473061389420980443649110976400000000 < (616475561204806663677665386204650184300976441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182725517722174433349074384017506647302929322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G022082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G022082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 616475561204806663677665386204650184300976441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G022082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G022082F02LogDown_exact : rdn (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK) = q11EdgeS003G022082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogArgument = N3.frac (616475561204806663677665386204650184300976441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (833350582946122778841960887298221952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616475561204806663677665386204650184300976441 : Int) * 1 * (833350582946122778841960887298221952800000000 : Int) = (616475561204806663677665386204650184300976441 : Int) * 26042205717066336838811277728069436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK) = N3.frac (616475561204806663677665386204650184300976441) (833350582946122778841960887298221952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (833350582946122778841960887298221952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813369620968 : Int) * 833350582946122778841960887298221952800000000 ≤ (616475561204806663677665386204650184300976441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70361103725026485690863472152221039737225216 rfl
  have hInt18 : (616475561204806663677665386204650184300976441 : Int) * 1099511627776 < ((813369620968 : Int)+1) * 833350582946122778841960887298221952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762989479221096293151097415146000913062774783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK)) = N3.frac (813369620968) 1099511627776 := root129_rdn_cert (813369620968 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F02LogDown = N3.frac (101671202621) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813369620968 : Int) * 137438953472 = (101671202621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK)) = q11EdgeS003G022082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F02LogUp_exact : rup (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK) = q11EdgeS003G022082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G022082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogArgument = N3.frac (616475561204806663677665386204650184300976441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (833350582946122778841960887298221952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616475561204806663677665386204650184300976441 : Int) * 1 * (833350582946122778841960887298221952800000000 : Int) = (616475561204806663677665386204650184300976441 : Int) * 26042205717066336838811277728069436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK) = N3.frac (616475561204806663677665386204650184300976441) (833350582946122778841960887298221952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (833350582946122778841960887298221952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813369620969 : Int)-1) * 833350582946122778841960887298221952800000000 < (616475561204806663677665386204650184300976441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70361103725026485690863472152221039737225215 rfl
  have hInt18 : (616475561204806663677665386204650184300976441 : Int) * 1099511627776 ≤ (813369620969 : Int) * 833350582946122778841960887298221952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 762989479221096293151097415146000913062774784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK)) = N3.frac (813369620969) 1099511627776 := root129_rup_cert (813369620969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F02LogUp = N3.frac (813369620969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813369620969 : Int) * 1099511627776 = (813369620969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082F02LogArgument / pow2z q11EdgeS003G022082F02LogK)) = q11EdgeS003G022082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F02LogY_exact : logCoordinate q11EdgeS003G022082F02LogDown = q11EdgeS003G022082F02LogY := by
  have hBridge1 : q11EdgeS003G022082F02LogDown = N3.frac (101671202621) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((101671202621 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35767750851 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082F02LogDown - (1 : Rat)) = N3.frac (-35767750851) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((101671202621 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239110156093 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082F02LogDown + (1 : Rat)) = N3.frac (239110156093) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35767750851 : Int) * 137438953472 * (239110156093 : Int) = (-35767750851 : Int) * 137438953472 * (239110156093 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082F02LogDown - (1 : Rat)) / (q11EdgeS003G022082F02LogDown + (1 : Rat))) = N3.frac (-35767750851) (239110156093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082F02LogDown = ((q11EdgeS003G022082F02LogDown - (1 : Rat)) / (q11EdgeS003G022082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082F02LogDown = N3.frac (-35767750851) (239110156093) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt23 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35767750851 : Int) * 239110156093 = (-35767750851 : Int) * 239110156093 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082F02LogDown = q11EdgeS003G022082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082F02LogH0 : Rat := ((33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644 : Rat) / 33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695)
def q11EdgeS003G022082F02LogH1 : Rat := ((595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447 : Rat) / 1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165)
def q11EdgeS003G022082F02LogH2 : Rat := ((2089240051828625747189882928684699120602397326477127583404601479157664 : Rat) / 10278999082154927358720777127237690003804172681607074290879640075729695)
def q11EdgeS003G022082F02LogH3 : Rat := ((36594355118395034716887073630033614344244973415 : Rat) / 251699769034274844874498969420228056530233136477)
def q11EdgeS003G022082F02LogH4 : Rat := ((640424322223459976288948 : Rat) / 5660193007935063677440251)
def q11EdgeS003G022082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F02LogP1 : Rat := ((1279332000939211224201 : Rat) / 57173666746818825024649)
def q11EdgeS003G022082F02LogP2 : Rat := ((1636690368627125948641145187665141088088401 : Rat) / 3268828169276296686681804797665299435457573201)
def q11EdgeS003G022082F02LogP3 : Rat := ((2093870364213676258883242481145483702651867274328892282118592601 : Rat) / 186890892402816861067650493222503454614621321483764987106902546831449)
def q11EdgeS003G022082F02LogP4 : Rat := ((2678755362756797423720936989741233928121997072951684953908351330415396018648390736801 : Rat) / 10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401)
def q11EdgeS003G022082F02LogP5 : Rat := ((3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001 : Rat) / 610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249)
def q11EdgeS003G022082F02LogP6 : Rat := ((4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201 : Rat) / 34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601)
theorem q11EdgeS003G022082F02LogH6_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 6 0 = q11EdgeS003G022082F02LogH6 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082F02LogH5_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 5 1 = q11EdgeS003G022082F02LogH5 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279332000939211224201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57173666746818825024649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH6)) = q11EdgeS003G022082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 5 0 q11EdgeS003G022082F02LogH6 q11EdgeS003G022082F02LogH5 q11EdgeS003G022082F02LogH6_exact hBridge32
theorem q11EdgeS003G022082F02LogH4_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 4 2 = q11EdgeS003G022082F02LogH4 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH4 = N3.frac (640424322223459976288948) (5660193007935063677440251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (628910334215007075271139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279332000939211224201 : Int) * (1 : Int) * (628910334215007075271139 : Int) = (1279332000939211224201 : Int) * 57173666746818825024649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH5) = N3.frac (1279332000939211224201) (628910334215007075271139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (628910334215007075271139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5660193007935063677440251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 628910334215007075271139 + (1279332000939211224201 : Int) * 9) * (5660193007935063677440251 : Int) = (640424322223459976288948 : Int) * 9 * 628910334215007075271139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH5)) = N3.frac (640424322223459976288948) (5660193007935063677440251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5660193007935063677440251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5660193007935063677440251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (640424322223459976288948 : Int) * 5660193007935063677440251 = (640424322223459976288948 : Int) * 5660193007935063677440251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH5)) = q11EdgeS003G022082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 4 1 q11EdgeS003G022082F02LogH5 q11EdgeS003G022082F02LogH4 q11EdgeS003G022082F02LogH5_exact hBridge32
theorem q11EdgeS003G022082F02LogH3_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 3 3 = q11EdgeS003G022082F02LogH3 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH3 = N3.frac (36594355118395034716887073630033614344244973415) (251699769034274844874498969420228056530233136477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F02LogH4 = N3.frac (640424322223459976288948) (5660193007935063677440251) := rfl
  have hInt19 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5660193007935063677440251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35957109862039263553499852774318293790033305211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279332000939211224201 : Int) * (640424322223459976288948 : Int) * (35957109862039263553499852774318293790033305211 : Int) = (91035036622253023341031550816474364887381172 : Int) * 57173666746818825024649 * 5660193007935063677440251 := rfl
  have hBridge23 : ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH4) = N3.frac (91035036622253023341031550816474364887381172) (35957109862039263553499852774318293790033305211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35957109862039263553499852774318293790033305211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251699769034274844874498969420228056530233136477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35957109862039263553499852774318293790033305211 + (91035036622253023341031550816474364887381172 : Int) * 7) * (251699769034274844874498969420228056530233136477 : Int) = (36594355118395034716887073630033614344244973415 : Int) * 7 * 35957109862039263553499852774318293790033305211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH4)) = N3.frac (36594355118395034716887073630033614344244973415) (251699769034274844874498969420228056530233136477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251699769034274844874498969420228056530233136477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251699769034274844874498969420228056530233136477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36594355118395034716887073630033614344244973415 : Int) * 251699769034274844874498969420228056530233136477 = (36594355118395034716887073630033614344244973415 : Int) * 251699769034274844874498969420228056530233136477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH4)) = q11EdgeS003G022082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 3 2 q11EdgeS003G022082F02LogH4 q11EdgeS003G022082F02LogH3 q11EdgeS003G022082F02LogH4_exact hBridge32
theorem q11EdgeS003G022082F02LogH2_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 2 4 = q11EdgeS003G022082F02LogH2 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH2 = N3.frac (2089240051828625747189882928684699120602397326477127583404601479157664) (10278999082154927358720777127237690003804172681607074290879640075729695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F02LogH3 = N3.frac (36594355118395034716887073630033614344244973415) (251699769034274844874498969420228056530233136477) := rfl
  have hInt19 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (251699769034274844874498969420228056530233136477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2055799816430985471744155425447538000760834536321414858175928015145939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279332000939211224201 : Int) * (36594355118395034716887073630033614344244973415 : Int) * (2055799816430985471744155425447538000760834536321414858175928015145939 : Int) = (6688047079528055089145500647432223968312558031142545045734692802345 : Int) * 57173666746818825024649 * 251699769034274844874498969420228056530233136477 := rfl
  have hBridge23 : ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH3) = N3.frac (6688047079528055089145500647432223968312558031142545045734692802345) (2055799816430985471744155425447538000760834536321414858175928015145939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2055799816430985471744155425447538000760834536321414858175928015145939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10278999082154927358720777127237690003804172681607074290879640075729695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2055799816430985471744155425447538000760834536321414858175928015145939 + (6688047079528055089145500647432223968312558031142545045734692802345 : Int) * 5) * (10278999082154927358720777127237690003804172681607074290879640075729695 : Int) = (2089240051828625747189882928684699120602397326477127583404601479157664 : Int) * 5 * 2055799816430985471744155425447538000760834536321414858175928015145939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH3)) = N3.frac (2089240051828625747189882928684699120602397326477127583404601479157664) (10278999082154927358720777127237690003804172681607074290879640075729695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10278999082154927358720777127237690003804172681607074290879640075729695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10278999082154927358720777127237690003804172681607074290879640075729695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2089240051828625747189882928684699120602397326477127583404601479157664 : Int) * 10278999082154927358720777127237690003804172681607074290879640075729695 = (2089240051828625747189882928684699120602397326477127583404601479157664 : Int) * 10278999082154927358720777127237690003804172681607074290879640075729695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH3)) = q11EdgeS003G022082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 2 3 q11EdgeS003G022082F02LogH3 q11EdgeS003G022082F02LogH2 q11EdgeS003G022082F02LogH3_exact hBridge32
theorem q11EdgeS003G022082F02LogH1_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 1 5 = q11EdgeS003G022082F02LogH1 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH1 = N3.frac (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447) (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F02LogH2 = N3.frac (2089240051828625747189882928684699120602397326477127583404601479157664) (10278999082154927358720777127237690003804172681607074290879640075729695) := rfl
  have hInt19 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10278999082154927358720777127237690003804172681607074290879640075729695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (587688068013982394026152265109368272604674078069086801822602773921358080187124085735036252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279332000939211224201 : Int) * (2089240051828625747189882928684699120602397326477127583404601479157664 : Int) * (587688068013982394026152265109368272604674078069086801822602773921358080187124085735036252055 : Int) = (2672831655948257141131651583593731776410333616274962319108168087769233087184204991731426464 : Int) * 57173666746818825024649 * 10278999082154927358720777127237690003804172681607074290879640075729695 := rfl
  have hBridge23 : ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH2) = N3.frac (2672831655948257141131651583593731776410333616274962319108168087769233087184204991731426464) (587688068013982394026152265109368272604674078069086801822602773921358080187124085735036252055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587688068013982394026152265109368272604674078069086801822602773921358080187124085735036252055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 587688068013982394026152265109368272604674078069086801822602773921358080187124085735036252055 + (2672831655948257141131651583593731776410333616274962319108168087769233087184204991731426464 : Int) * 3) * (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 : Int) = (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447 : Int) * 3 * 587688068013982394026152265109368272604674078069086801822602773921358080187124085735036252055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH2)) = N3.frac (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447) (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447 : Int) * 1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 = (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447 : Int) * 1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH2)) = q11EdgeS003G022082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 1 4 q11EdgeS003G022082F02LogH2 q11EdgeS003G022082F02LogH1 q11EdgeS003G022082F02LogH2_exact hBridge32
theorem q11EdgeS003G022082F02LogH0_exact : hsum (q11EdgeS003G022082F02LogY ^ 2) 0 6 = q11EdgeS003G022082F02LogH0 := by
  have hBridge1 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt2 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge6 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge8 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F02LogH0 = N3.frac (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644) (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F02LogH1 = N3.frac (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447) (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165) := rfl
  have hInt19 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279332000939211224201 : Int) * (595706562981827165449547219860149467933905078917911688779927278184665779448676700710230531447 : Int) * (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) = (254035489730720400503877381618597251325608578071750526651741759419982551991069429511681385726891569201754565982949 : Int) * 57173666746818825024649 * 1763064204041947182078456795328104817814022234207260405467808321764074240561372257205108756165 := rfl
  have hBridge23 : ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH1) = N3.frac (254035489730720400503877381618597251325608578071750526651741759419982551991069429511681385726891569201754565982949) (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 + (254035489730720400503877381618597251325608578071750526651741759419982551991069429511681385726891569201754565982949 : Int) * 1) * (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) = (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644 : Int) * 1 * 33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH1)) = N3.frac (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644) (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644 : Int) * 33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 = (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644 : Int) * 33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F02LogY ^ 2) * q11EdgeS003G022082F02LogH1)) = q11EdgeS003G022082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 0 5 q11EdgeS003G022082F02LogH1 q11EdgeS003G022082F02LogH0 q11EdgeS003G022082F02LogH1_exact hBridge32
theorem q11EdgeS003G022082F02LogP0_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F02LogP0 := by
  have hBridge1 : q11EdgeS003G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082F02LogP1_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F02LogP1 := by
  have hBridge1 : q11EdgeS003G022082F02LogP1 = N3.frac (1279332000939211224201) (57173666746818825024649) := rfl
  have hBridge2 : q11EdgeS003G022082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt4 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge8 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge10 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1279332000939211224201 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 1 * 57173666746818825024649 := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogP0 * (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1279332000939211224201 : Int) * 57173666746818825024649 = (1279332000939211224201 : Int) * 57173666746818825024649 := rfl
  have hBridge19 : (q11EdgeS003G022082F02LogP0 * (q11EdgeS003G022082F02LogY ^ 2)) = q11EdgeS003G022082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 0 q11EdgeS003G022082F02LogP0 q11EdgeS003G022082F02LogP1 q11EdgeS003G022082F02LogP0_exact hBridge19
theorem q11EdgeS003G022082F02LogP2_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F02LogP2 := by
  have hBridge1 : q11EdgeS003G022082F02LogP2 = N3.frac (1636690368627125948641145187665141088088401) (3268828169276296686681804797665299435457573201) := rfl
  have hBridge2 : q11EdgeS003G022082F02LogP1 = N3.frac (1279332000939211224201) (57173666746818825024649) := rfl
  have hBridge3 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt4 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge8 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge10 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge9.trans hBridge8
  have hInt11 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3268828169276296686681804797665299435457573201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1279332000939211224201 : Int) * (1279332000939211224201 : Int) * (3268828169276296686681804797665299435457573201 : Int) = (1636690368627125948641145187665141088088401 : Int) * 57173666746818825024649 * 57173666746818825024649 := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogP1 * (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (1636690368627125948641145187665141088088401) (3268828169276296686681804797665299435457573201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3268828169276296686681804797665299435457573201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3268828169276296686681804797665299435457573201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1636690368627125948641145187665141088088401 : Int) * 3268828169276296686681804797665299435457573201 = (1636690368627125948641145187665141088088401 : Int) * 3268828169276296686681804797665299435457573201 := rfl
  have hBridge19 : (q11EdgeS003G022082F02LogP1 * (q11EdgeS003G022082F02LogY ^ 2)) = q11EdgeS003G022082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 1 q11EdgeS003G022082F02LogP1 q11EdgeS003G022082F02LogP2 q11EdgeS003G022082F02LogP1_exact hBridge19
theorem q11EdgeS003G022082F02LogP3_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F02LogP3 := by
  have hBridge1 : q11EdgeS003G022082F02LogP3 = N3.frac (2093870364213676258883242481145483702651867274328892282118592601) (186890892402816861067650493222503454614621321483764987106902546831449) := rfl
  have hBridge2 : q11EdgeS003G022082F02LogP2 = N3.frac (1636690368627125948641145187665141088088401) (3268828169276296686681804797665299435457573201) := rfl
  have hBridge3 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt4 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge8 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge10 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge9.trans hBridge8
  have hInt11 : (3268828169276296686681804797665299435457573201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186890892402816861067650493222503454614621321483764987106902546831449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1636690368627125948641145187665141088088401 : Int) * (1279332000939211224201 : Int) * (186890892402816861067650493222503454614621321483764987106902546831449 : Int) = (2093870364213676258883242481145483702651867274328892282118592601 : Int) * 3268828169276296686681804797665299435457573201 * 57173666746818825024649 := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogP2 * (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (2093870364213676258883242481145483702651867274328892282118592601) (186890892402816861067650493222503454614621321483764987106902546831449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186890892402816861067650493222503454614621321483764987106902546831449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186890892402816861067650493222503454614621321483764987106902546831449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2093870364213676258883242481145483702651867274328892282118592601 : Int) * 186890892402816861067650493222503454614621321483764987106902546831449 = (2093870364213676258883242481145483702651867274328892282118592601 : Int) * 186890892402816861067650493222503454614621321483764987106902546831449 := rfl
  have hBridge19 : (q11EdgeS003G022082F02LogP2 * (q11EdgeS003G022082F02LogY ^ 2)) = q11EdgeS003G022082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 2 q11EdgeS003G022082F02LogP2 q11EdgeS003G022082F02LogP3 q11EdgeS003G022082F02LogP2_exact hBridge19
theorem q11EdgeS003G022082F02LogP4_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F02LogP4 := by
  have hBridge1 : q11EdgeS003G022082F02LogP4 = N3.frac (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801) (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401) := rfl
  have hBridge2 : q11EdgeS003G022082F02LogP3 = N3.frac (2093870364213676258883242481145483702651867274328892282118592601) (186890892402816861067650493222503454614621321483764987106902546831449) := rfl
  have hBridge3 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt4 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge8 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge10 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge9.trans hBridge8
  have hInt11 : (186890892402816861067650493222503454614621321483764987106902546831449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2093870364213676258883242481145483702651867274328892282118592601 : Int) * (1279332000939211224201 : Int) * (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 : Int) = (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801 : Int) * 186890892402816861067650493222503454614621321483764987106902546831449 * 57173666746818825024649 := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogP3 * (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801) (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801 : Int) * 10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 = (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801 : Int) * 10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 := rfl
  have hBridge19 : (q11EdgeS003G022082F02LogP3 * (q11EdgeS003G022082F02LogY ^ 2)) = q11EdgeS003G022082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 3 q11EdgeS003G022082F02LogP3 q11EdgeS003G022082F02LogP4 q11EdgeS003G022082F02LogP3_exact hBridge19
theorem q11EdgeS003G022082F02LogP5_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F02LogP5 := by
  have hBridge1 : q11EdgeS003G022082F02LogP5 = N3.frac (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001) (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249) := rfl
  have hBridge2 : q11EdgeS003G022082F02LogP4 = N3.frac (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801) (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401) := rfl
  have hBridge3 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt4 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge8 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge10 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge9.trans hBridge8
  have hInt11 : (10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2678755362756797423720936989741233928121997072951684953908351330415396018648390736801 : Int) * (1279332000939211224201 : Int) * (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 : Int) = (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001 : Int) * 10685237600254225345930041183806695865539528692165214578592777707661056003402256104273386401 * 57173666746818825024649 := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogP4 * (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001) (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001 : Int) * 610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 = (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001 : Int) * 610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 := rfl
  have hBridge19 : (q11EdgeS003G022082F02LogP4 * (q11EdgeS003G022082F02LogY ^ 2)) = q11EdgeS003G022082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 4 q11EdgeS003G022082F02LogP4 q11EdgeS003G022082F02LogP5 q11EdgeS003G022082F02LogP4_exact hBridge19
theorem q11EdgeS003G022082F02LogP6_exact : (q11EdgeS003G022082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F02LogP6 := by
  have hBridge1 : q11EdgeS003G022082F02LogP6 = N3.frac (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201) (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601) := rfl
  have hBridge2 : q11EdgeS003G022082F02LogP5 = N3.frac (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001) (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249) := rfl
  have hBridge3 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hInt4 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge8 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge10 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge9.trans hBridge8
  have hInt11 : (610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3427017458262296265273559311526736430461818855173201927217369654328924331926534158626073421289455592521001 : Int) * (1279332000939211224201 : Int) * (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 : Int) = (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201 : Int) * 610914213667513184747999329750566927623893141817510850461090322860767632415172174588394042350106187480033526398249 * 57173666746818825024649 := rfl
  have hBridge15 : (q11EdgeS003G022082F02LogP5 * (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201) (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201 : Int) * 34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 = (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201 : Int) * 34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 := rfl
  have hBridge19 : (q11EdgeS003G022082F02LogP5 * (q11EdgeS003G022082F02LogY ^ 2)) = q11EdgeS003G022082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02LogY ^ 2) 5 q11EdgeS003G022082F02LogP5 q11EdgeS003G022082F02LogP6 q11EdgeS003G022082F02LogP5_exact hBridge19
def q11EdgeS003G022082F02LogPositive : QI := ⟨((3479184821761 : Rat) / 1099511627776), ((434898102731 : Rat) / 137438953472)⟩
theorem q11EdgeS003G022082F02LogPositive_exact : logPos q11EdgeS003G022082F02LogArgument q11EdgeS003G022082F02LogK = q11EdgeS003G022082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082F02LogArgument q11EdgeS003G022082F02LogK q11EdgeS003G022082F02LogDown q11EdgeS003G022082F02LogUp q11EdgeS003G022082F02LogY q11EdgeS003G022082F02LogH0 q11EdgeS003G022082F02LogP6 q11EdgeS003G022082F02LogPositive
    q11EdgeS003G022082F02LogDown_exact q11EdgeS003G022082F02LogUp_exact q11EdgeS003G022082F02LogY_exact q11EdgeS003G022082F02LogH0_exact q11EdgeS003G022082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02LogDown = N3.frac (101671202621) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G022082F02LogUp = N3.frac (813369620969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F02LogY = N3.frac (-35767750851) (239110156093) := rfl
  have hBridge7 : q11EdgeS003G022082F02LogH0 = N3.frac (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644) (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695) := rfl
  have hBridge8 : q11EdgeS003G022082F02LogP6 = N3.frac (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201) (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (101671202621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101671202620 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239110156093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239110156092 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35767750851 : Int) * 1 < (0 : Int) * 239110156093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35767750850 rfl
  have hBridge16 : q11EdgeS003G022082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082F02LogY) = N3.frac (35767750851) (239110156093) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35767750851) (239110156093))
  have hInt18 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35767750851 : Int) * (33854317241443945561643840517899778270639731378034847302011709516762202334825539031873353714982731880603598517886644 : Int) * (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) = (-1210892784322680656331284149643018074972385560311117312294184377080136061326090360643821863463297619672764191281802349652534044 : Int) * 239110156093 * 33600281751713225161139963136281181019314122799963096775359967757342219782834469602361672329255840311401843951903695 := rfl
  have hBridge22 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0) = N3.frac (-1210892784322680656331284149643018074972385560311117312294184377080136061326090360643821863463297619672764191281802349652534044) (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1210892784322680656331284149643018074972385560311117312294184377080136061326090360643821863463297619672764191281802349652534044 : Int) * (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) = (-2421785568645361312662568299286036149944771120622234624588368754160272122652180721287643726926595239345528382563604699305068088 : Int) * 1 * 8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) = N3.frac (-2421785568645361312662568299286036149944771120622234624588368754160272122652180721287643726926595239345528382563604699305068088) (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8351688708157333232251679955952933152121665447469399175917104427199636200558424928459507046539693600969966400243273989896474627324203619557923638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35767750851 : Int) * (4384293102132313267977683878603052656191188492822752562707179258562729677885654019135627978123319744298055254356475169011945201 : Int) * (8351688708157333232251679955952933152121665447469399175917104427199636200558424928459507046539693600969966400243273989896474627324203619557923638893 : Int) = (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * 239110156093 * 34928205663121269117407969605582089866574011560922640612351483933835701210080364448936385423915702503852684816051787871376146629615439601 := rfl
  have hBridge32 : ((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) = N3.frac (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051) (8351688708157333232251679955952933152121665447469399175917104427199636200558424928459507046539693600969966400243273989896474627324203619557923638893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239110156093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35767750851 : Int) * (-35767750851 : Int) * (57173666746818825024649 : Int) = (1279332000939211224201 : Int) * 239110156093 * 239110156093 := rfl
  have hBridge37 : (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) = N3.frac (1279332000939211224201) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082F02LogY ^ 2) = (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogY) := pow_two q11EdgeS003G022082F02LogY
  have hBridge39 : (q11EdgeS003G022082F02LogY ^ 2) = N3.frac (1279332000939211224201) (57173666746818825024649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57173666746818825024649 - (1279332000939211224201 : Int) * 1) * (57173666746818825024649 : Int) = (55894334745879613800448 : Int) * 1 * 57173666746818825024649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2)) = N3.frac (55894334745879613800448) (57173666746818825024649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8351688708157333232251679955952933152121665447469399175917104427199636200558424928459507046539693600969966400243273989896474627324203619557923638893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57173666746818825024649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8164809271623330742349686963329714288041140725861361503530495197206613928355397827781173669308566284322103639388781761023351332147863775060569358336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (55894334745879613800448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * 57173666746818825024649 * (8164809271623330742349686963329714288041140725861361503530495197206613928355397827781173669308566284322103639388781761023351332147863775060569358336 : Int) = (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * 8351688708157333232251679955952933152121665447469399175917104427199636200558424928459507046539693600969966400243273989896474627324203619557923638893 * (55894334745879613800448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))) = N3.frac (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051) (8164809271623330742349686963329714288041140725861361503530495197206613928355397827781173669308566284322103639388781761023351332147863775060569358336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8164809271623330742349686963329714288041140725861361503530495197206613928355397827781173669308566284322103639388781761023351332147863775060569358336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * (4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 : Int) = (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * 1 * 8164809271623330742349686963329714288041140725861361503530495197206613928355397827781173669308566284322103639388781761023351332147863775060569358336 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2)))) = N3.frac (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051) (4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G022082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G022082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((813369620969 : Int) * 137438953472 - (101671202621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G022082F02LogUp - q11EdgeS003G022082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813369620968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (101671202621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (813369620968 : Int) = (1 : Int) * 1099511627776 * (101671202621 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082F02LogUp - q11EdgeS003G022082F02LogDown) / q11EdgeS003G022082F02LogDown) = N3.frac (1) (813369620968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2421785568645361312662568299286036149944771120622234624588368754160272122652180721287643726926595239345528382563604699305068088 : Int) * 4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 - (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * 8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635) * (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) = (-67682046636927015388085689680830047026260936664076605048501298146779953294047893497314794947610259287405331495745546111007944676273905831289363834517 : Int) * 8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 * 4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) = N3.frac (-67682046636927015388085689680830047026260936664076605048501298146779953294047893497314794947610259287405331495745546111007944676273905831289363834517) (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-67682046636927015388085689680830047026260936664076605048501298146779953294047893497314794947610259287405331495745546111007944676273905831289363834517 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240) * (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 : Int) = (13551472678145259607105049485590043375901465812160685500342542478563791622684737099522590785667220564401231659056776721059002477523075717434477949226890799342643583 : Int) * 224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogK : Rat) * L2.lo)) = N3.frac (13551472678145259607105049485590043375901465812160685500342542478563791622684737099522590785667220564401231659056776721059002477523075717434477949226890799342643583) (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2421785568645361312662568299286036149944771120622234624588368754160272122652180721287643726926595239345528382563604699305068088 : Int) * 4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 + (156816303334826477805307393597913317334680192632862415366932141789266623473077557423629927898939779167061868221653836183787371792233116051 : Int) * 8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635) * (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) = (-67682046619677222021254777122246233730490471757261783858886432456417417697228564915276263631010967218521955787368740606626022696057294934143721068907 : Int) * 8034168614420928738452631663336459025066588750498546284595986846721545319092662588601563112088882867391176634987720495953463635 * 4082404635811665371174843481664857144020570362930680751765247598603306964177698913890586834654283142161051819694390880511675666073931887530284679168 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) = N3.frac (-67682046619677222021254777122246233730490471757261783858886432456417417697228564915276263631010967218521955787368740606626022696057294934143721068907) (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813369620968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67682046619677222021254777122246233730490471757261783858886432456417417697228564915276263631010967218521955787368740606626022696057294934143721068907 : Int) * 813369620968 + (1 : Int) * 224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240) * (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) = (-67682046619401170089658876938969429005377158367204943515641050376514361120592443299563584669318115890994741914083782138736169984923622720941718821227 : Int) * 224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 * 813369620968 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogUp - q11EdgeS003G022082F02LogDown) / q11EdgeS003G022082F02LogDown)) = N3.frac (-67682046619401170089658876938969429005377158367204943515641050376514361120592443299563584669318115890994741914083782138736169984923622720941718821227) (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-67682046619401170089658876938969429005377158367204943515641050376514361120592443299563584669318115890994741914083782138736169984923622720941718821227 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240) * (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 : Int) = (13551472678479538577814840173469774096382515545405190376430988230136811210777367357841818379917728121273227603293373626507268772799073653730718866842024681275299457 : Int) * 224532254969641595414616391491567142921131369961187441347088617923181883029773440263982275905985572818857850083191498428142161634066253814165657354240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogUp - q11EdgeS003G022082F02LogDown) / q11EdgeS003G022082F02LogDown)) + ((q11EdgeS003G022082F02LogK : Rat) * L2.hi)) = N3.frac (13551472678479538577814840173469774096382515545405190376430988230136811210777367357841818379917728121273227603293373626507268772799073653730718866842024681275299457) (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3479184821761 : Int) * 4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 ≤ (13551472678145259607105049485590043375901465812160685500342542478563791622684737099522590785667220564401231659056776721059002477523075717434477949226890799342643583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2720679855345460617071141679591706045075670796746743996453734262214885259103444163988150940423103350038024897266014846535478849187114756458410736627836715330961408 rfl
  have hInt115 : (13551472678145259607105049485590043375901465812160685500342542478563791622684737099522590785667220564401231659056776721059002477523075717434477949226890799342643583 : Int) * 1099511627776 < ((3479184821761 : Int)+1) * 4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1561933040041074940000856754314222431660996263365015977970410824515726218362632501203161389937034070975956923473569092599923098484131844916514063372163284669038591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogK : Rat) * L2.lo))) = N3.frac (3479184821761) 1099511627776 := root129_rdn_cert (3479184821761 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3479184821848 : Int)-1) * 4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 < (13551472678479538577814840173469774096382515545405190376430988230136811210777367357841818379917728121273227603293373626507268772799073653730718866842024681275299457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959586068511188039768754956354111006598441742311554253899736630643220590906148950927313099968440660486377493849433356920461469356510915086644352572093547918917631 rfl
  have hInt119 : (13551472678479538577814840173469774096382515545405190376430988230136811210777367357841818379917728121273227603293373626507268772799073653730718866842024681275299457 : Int) * 1099511627776 ≤ (3479184821848 : Int) * 4282612895386535557071998433905928476736667060111759974424145086730611477466076665191312330360137421013981820739583939135401947671246601374924800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2323026826875347517303243477551817470138225317800205720524408456087390886559927714263999230391696760527604326890150582214940478314735686288280447427906452081082368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogUp - q11EdgeS003G022082F02LogDown) / q11EdgeS003G022082F02LogDown)) + ((q11EdgeS003G022082F02LogK : Rat) * L2.hi))) = N3.frac (3479184821848) 1099511627776 := root129_rup_cert (3479184821848 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082F02LogPositive.lo = N3.frac (3479184821761) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082F02LogPositive.hi = N3.frac (434898102731) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3479184821761 : Int) * 1099511627776 = (3479184821761 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogK : Rat) * L2.lo))) = q11EdgeS003G022082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3479184821848 : Int) * 137438953472 = (434898102731 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082F02LogY * q11EdgeS003G022082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082F02LogY) * q11EdgeS003G022082F02LogP6) / ((1 : Rat) - (q11EdgeS003G022082F02LogY ^ 2))))) + ((q11EdgeS003G022082F02LogUp - q11EdgeS003G022082F02LogDown) / q11EdgeS003G022082F02LogDown)) + ((q11EdgeS003G022082F02LogK : Rat) * L2.hi))) = q11EdgeS003G022082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082F02LogValue : QI := ⟨((3479184821761 : Rat) / 1099511627776), ((434898102731 : Rat) / 137438953472)⟩
theorem q11EdgeS003G022082F02LogValue_exact : logI q11EdgeS003G022082F02LogArgument = q11EdgeS003G022082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082F02LogArgument q11EdgeS003G022082F02LogK q11EdgeS003G022082F02LogPositive q11EdgeS003G022082F02LogValue q11EdgeS003G022082F02LogK_exact q11EdgeS003G022082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02LogArgument = N3.frac (616475561204806663677665386204650184300976441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (616475561204806663677665386204650184300976441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616475561204806663677665386204650184300976440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F02LogPositive.lo = N3.frac (3479184821761) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082F02LogPositive.hi = N3.frac (434898102731) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G022082F02LogValue.lo = N3.frac (3479184821761) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082F02LogValue.hi = N3.frac (434898102731) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3479184821761 : Int) * 1099511627776 = (3479184821761 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082F02LogPositive.lo = q11EdgeS003G022082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (434898102731 : Int) * 137438953472 = (434898102731 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G022082F02LogPositive.hi = q11EdgeS003G022082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082F02AtanMagnitude : Rat := ((24774397017896331478229 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082F02AtanReduced : Rat := ((1644631753450000000000 : Rat) / 24774397017896331478229)
def q11EdgeS003G022082F02AtanRatio : Rat := ((1644631753450000000000 : Rat) / 24774397017896331478229)
def q11EdgeS003G022082F02AtanDown : Rat := ((72990343015 : Rat) / 1099511627776)
def q11EdgeS003G022082F02AtanUp : Rat := ((9123792877 : Rat) / 137438953472)
def q11EdgeS003G022082F02AtanIndex : Nat := 0
theorem q11EdgeS003G022082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082F02AtanArgument = q11EdgeS003G022082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082F02AtanArgument = N3.frac (24774397017896331478229) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (24774397017896331478229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24774397017896331478229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082F02AtanMagnitude = N3.frac (24774397017896331478229) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24774397017896331478229 : Int) * 1644631753450000000000 = (24774397017896331478229 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082F02AtanArgument = q11EdgeS003G022082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082F02AtanMagnitude = q11EdgeS003G022082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G022082F02AtanMagnitude = N3.frac (24774397017896331478229) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (24774397017896331478229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23129765264446331478228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (24774397017896331478229 : Int) = (1644631753450000000000 : Int) * 1 * (24774397017896331478229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082F02AtanMagnitude) = N3.frac (1644631753450000000000) (24774397017896331478229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082F02AtanReduced = N3.frac (1644631753450000000000) (24774397017896331478229) := rfl
  have hInt14 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 24774397017896331478229 = (1644631753450000000000 : Int) * 24774397017896331478229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082F02AtanMagnitude) = q11EdgeS003G022082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082F02AtanIndex_exact : atIdx q11EdgeS003G022082F02AtanReduced = q11EdgeS003G022082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G022082F02AtanReduced = N3.frac (1644631753450000000000) (24774397017896331478229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24774397017896331478229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24774397017896331478228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1644631753450000000000 : Int) * 8 < (1 : Int) * 24774397017896331478229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11617342990296331478228 rfl
  have hBridge13 : q11EdgeS003G022082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G022082F02AtanIndex]
theorem q11EdgeS003G022082F02AtanRatio_exact : (q11EdgeS003G022082F02AtanReduced - (q11EdgeS003G022082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082F02AtanReduced * ((q11EdgeS003G022082F02AtanIndex : Rat) / 4)) = q11EdgeS003G022082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G022082F02AtanReduced = N3.frac (1644631753450000000000) (24774397017896331478229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G022082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G022082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G022082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 1 - (0 : Int) * 24774397017896331478229) * (24774397017896331478229 : Int) = (1644631753450000000000 : Int) * 24774397017896331478229 * 1 := rfl
  have hBridge16 : (q11EdgeS003G022082F02AtanReduced - ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1644631753450000000000) (24774397017896331478229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24774397017896331478229 * 1 := rfl
  have hBridge22 : (q11EdgeS003G022082F02AtanReduced * ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082F02AtanReduced * ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1644631753450000000000 : Int) * 1 * (24774397017896331478229 : Int) = (1644631753450000000000 : Int) * 24774397017896331478229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F02AtanReduced - ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F02AtanReduced * ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1644631753450000000000) (24774397017896331478229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082F02AtanRatio = N3.frac (1644631753450000000000) (24774397017896331478229) := rfl
  have hInt35 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24774397017896331478229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1644631753450000000000 : Int) * 24774397017896331478229 = (1644631753450000000000 : Int) * 24774397017896331478229 := rfl
  have hBridge38 : ((q11EdgeS003G022082F02AtanReduced - ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F02AtanReduced * ((q11EdgeS003G022082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082F02AtanDown_exact : rdn q11EdgeS003G022082F02AtanRatio = q11EdgeS003G022082F02AtanDown := by
  have hBridge1 : q11EdgeS003G022082F02AtanRatio = N3.frac (1644631753450000000000) (24774397017896331478229) := rfl
  have hInt2 : 0 < (24774397017896331478229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72990343015 : Int) * 24774397017896331478229 ≤ (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1860275521123285279565 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 < ((72990343015 : Int)+1) * 24774397017896331478229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22914121496773046198663 rfl
  have hBridge5 : (rdn q11EdgeS003G022082F02AtanRatio) = N3.frac (72990343015) 1099511627776 := root129_rdn_cert (72990343015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72990343015 : Int) * 1099511627776 = (72990343015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082F02AtanRatio) = q11EdgeS003G022082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082F02AtanUp_exact : rup q11EdgeS003G022082F02AtanRatio = q11EdgeS003G022082F02AtanUp := by
  have hBridge1 : q11EdgeS003G022082F02AtanRatio = N3.frac (1644631753450000000000) (24774397017896331478229) := rfl
  have hInt2 : 0 < (24774397017896331478229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72990343016 : Int)-1) * 24774397017896331478229 < (1644631753450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1860275521123285279564 rfl
  have hInt4 : (1644631753450000000000 : Int) * 1099511627776 ≤ (72990343016 : Int) * 24774397017896331478229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22914121496773046198664 rfl
  have hBridge5 : (rup q11EdgeS003G022082F02AtanRatio) = N3.frac (72990343016) 1099511627776 := root129_rup_cert (72990343016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F02AtanUp = N3.frac (9123792877) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72990343016 : Int) * 137438953472 = (9123792877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082F02AtanRatio) = q11EdgeS003G022082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082F02AtanH0 : Rat := ((1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G022082F02AtanH1 : Rat := ((492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G022082F02AtanH2 : Rat := ((1220583969370528614838018813287055597886195537554217681497847991224524055893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G022082F02AtanH3 : Rat := ((144194519317024491933507404396789288492523633864799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G022082F02AtanH4 : Rat := ((13250235704199894688155911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G022082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F02AtanP1 : Rat := ((5327590173447359290225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G022082F02AtanP2 : Rat := ((28383217056212863846006060252400615780550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G022082F02AtanP3 : Rat := ((151214148279503137858738372595799255107172758106948186959680140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G022082F02AtanP4 : Rat := ((805607010460092828625175244687538137268121993485211755239738619976141186528028187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G022082F02AtanP5 : Rat := ((4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G022082F02AtanP6 : Rat := ((22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G022082F02AtanH6_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 6 0 = q11EdgeS003G022082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082F02AtanH5_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 5 1 = q11EdgeS003G022082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5327590173447359290225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH6)) = q11EdgeS003G022082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F02AtanDown ^ 2) 5 0 q11EdgeS003G022082F02AtanH6 q11EdgeS003G022082F02AtanH5 q11EdgeS003G022082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58c7bf2115cbbcc9 : q11EdgeS003G022082F02AtanH4 = N3.frac (13250235704199894688155911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanH4_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 4 2 = q11EdgeS003G022082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH4 = N3.frac (13250235704199894688155911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58c7bf2115cbbcc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5327590173447359290225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5327590173447359290225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH5) = N3.frac (-5327590173447359290225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5327590173447359290225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13250235704199894688155911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH5)) = N3.frac (13250235704199894688155911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13250235704199894688155911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13250235704199894688155911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH5)) = q11EdgeS003G022082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F02AtanDown ^ 2) 4 1 q11EdgeS003G022082F02AtanH5 q11EdgeS003G022082F02AtanH4 q11EdgeS003G022082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73623a1e8d30dbb4 : q11EdgeS003G022082F02AtanH3 = N3.frac (144194519317024491933507404396789288492523633864799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanH3_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 3 3 = q11EdgeS003G022082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH3 = N3.frac (144194519317024491933507404396789288492523633864799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73623a1e8d30dbb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F02AtanH4 = N3.frac (13250235704199894688155911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58c7bf2115cbbcc9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5327590173447359290225 : Int) * (13250235704199894688155911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-70591825533556709808199148874675779059098269975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH4) = N3.frac (-70591825533556709808199148874675779059098269975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-70591825533556709808199148874675779059098269975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144194519317024491933507404396789288492523633864799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH4)) = N3.frac (144194519317024491933507404396789288492523633864799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144194519317024491933507404396789288492523633864799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144194519317024491933507404396789288492523633864799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH4)) = q11EdgeS003G022082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F02AtanDown ^ 2) 3 2 q11EdgeS003G022082F02AtanH4 q11EdgeS003G022082F02AtanH3 q11EdgeS003G022082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a54eab7c386dfa28 : q11EdgeS003G022082F02AtanH2 = N3.frac (1220583969370528614838018813287055597886195537554217681497847991224524055893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanH2_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 2 4 = q11EdgeS003G022082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH2 = N3.frac (1220583969370528614838018813287055597886195537554217681497847991224524055893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a54eab7c386dfa28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F02AtanH3 = N3.frac (144194519317024491933507404396789288492523633864799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73623a1e8d30dbb4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5327590173447359290225 : Int) * (144194519317024491933507404396789288492523633864799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-768209304178345112641270945557386716450160596117251296085021254252289775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH3) = N3.frac (-768209304178345112641270945557386716450160596117251296085021254252289775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-768209304178345112641270945557386716450160596117251296085021254252289775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220583969370528614838018813287055597886195537554217681497847991224524055893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH3)) = N3.frac (1220583969370528614838018813287055597886195537554217681497847991224524055893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220583969370528614838018813287055597886195537554217681497847991224524055893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220583969370528614838018813287055597886195537554217681497847991224524055893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH3)) = q11EdgeS003G022082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F02AtanDown ^ 2) 2 3 q11EdgeS003G022082F02AtanH3 q11EdgeS003G022082F02AtanH2 q11EdgeS003G022082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23b7cde9fefa0030 : q11EdgeS003G022082F02AtanH1 = N3.frac (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanH1_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 1 5 = q11EdgeS003G022082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH1 = N3.frac (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23b7cde9fefa0030
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F02AtanH2 = N3.frac (1220583969370528614838018813287055597886195537554217681497847991224524055893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a54eab7c386dfa28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5327590173447359290225 : Int) * (1220583969370528614838018813287055597886195537554217681497847991224524055893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1300554232217160164484788767524845546212085781936156804131319206629117397799358929949346141709185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH2) = N3.frac (-1300554232217160164484788767524845546212085781936156804131319206629117397799358929949346141709185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1300554232217160164484788767524845546212085781936156804131319206629117397799358929949346141709185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH2)) = N3.frac (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH2)) = q11EdgeS003G022082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F02AtanDown ^ 2) 1 4 q11EdgeS003G022082F02AtanH2 q11EdgeS003G022082F02AtanH1 q11EdgeS003G022082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36ba207ec9e0d463 : q11EdgeS003G022082F02AtanH0 = N3.frac (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanH0_exact : hsum (-q11EdgeS003G022082F02AtanDown ^ 2) 0 6 = q11EdgeS003G022082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge8 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (-5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F02AtanH0 = N3.frac (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36ba207ec9e0d463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F02AtanH1 = N3.frac (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23b7cde9fefa0030
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5327590173447359290225 : Int) * (492112451065513068868765225357641692927012658882450633053635292200303639257528608125354895940639871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2621773458527721881727858812724094648581193007236440940621419521563797424799284743502741139869381502145821069422895560975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH1) = N3.frac (-2621773458527721881727858812724094648581193007236440940621419521563797424799284743502741139869381502145821069422895560975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2621773458527721881727858812724094648581193007236440940621419521563797424799284743502741139869381502145821069422895560975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH1)) = N3.frac (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F02AtanDown ^ 2)) * q11EdgeS003G022082F02AtanH1)) = q11EdgeS003G022082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F02AtanDown ^ 2) 0 5 q11EdgeS003G022082F02AtanH1 q11EdgeS003G022082F02AtanH0 q11EdgeS003G022082F02AtanH1_exact hBridge33
theorem q11EdgeS003G022082F02AtanP0_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee5be9f79018eaea : q11EdgeS003G022082F02AtanP1 = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanP1_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP1 = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee5be9f79018eaea
  have hBridge2 : q11EdgeS003G022082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge10 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5327590173447359290225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02AtanP0 * (q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5327590173447359290225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5327590173447359290225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F02AtanP0 * (q11EdgeS003G022082F02AtanDown ^ 2)) = q11EdgeS003G022082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02AtanDown ^ 2) 0 q11EdgeS003G022082F02AtanP0 q11EdgeS003G022082F02AtanP1 q11EdgeS003G022082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e0f2edbb95cec59 : q11EdgeS003G022082F02AtanP2 = N3.frac (28383217056212863846006060252400615780550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanP2_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP2 = N3.frac (28383217056212863846006060252400615780550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e0f2edbb95cec59
  have hBridge2 : q11EdgeS003G022082F02AtanP1 = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee5be9f79018eaea
  have hBridge3 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge10 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5327590173447359290225 : Int) * (5327590173447359290225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28383217056212863846006060252400615780550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02AtanP1 * (q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (28383217056212863846006060252400615780550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28383217056212863846006060252400615780550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28383217056212863846006060252400615780550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F02AtanP1 * (q11EdgeS003G022082F02AtanDown ^ 2)) = q11EdgeS003G022082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02AtanDown ^ 2) 1 q11EdgeS003G022082F02AtanP1 q11EdgeS003G022082F02AtanP2 q11EdgeS003G022082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c25d107f44d4f7ae : q11EdgeS003G022082F02AtanP3 = N3.frac (151214148279503137858738372595799255107172758106948186959680140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanP3_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP3 = N3.frac (151214148279503137858738372595799255107172758106948186959680140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c25d107f44d4f7ae
  have hBridge2 : q11EdgeS003G022082F02AtanP2 = N3.frac (28383217056212863846006060252400615780550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e0f2edbb95cec59
  have hBridge3 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge10 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28383217056212863846006060252400615780550625 : Int) * (5327590173447359290225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (151214148279503137858738372595799255107172758106948186959680140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02AtanP2 * (q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (151214148279503137858738372595799255107172758106948186959680140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151214148279503137858738372595799255107172758106948186959680140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (151214148279503137858738372595799255107172758106948186959680140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F02AtanP2 * (q11EdgeS003G022082F02AtanDown ^ 2)) = q11EdgeS003G022082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02AtanDown ^ 2) 2 q11EdgeS003G022082F02AtanP2 q11EdgeS003G022082F02AtanP3 q11EdgeS003G022082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_743a57e24ede6efc : q11EdgeS003G022082F02AtanP4 = N3.frac (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanP4_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP4 = N3.frac (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_743a57e24ede6efc
  have hBridge2 : q11EdgeS003G022082F02AtanP3 = N3.frac (151214148279503137858738372595799255107172758106948186959680140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c25d107f44d4f7ae
  have hBridge3 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge10 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151214148279503137858738372595799255107172758106948186959680140625 : Int) * (5327590173447359290225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02AtanP3 * (q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F02AtanP3 * (q11EdgeS003G022082F02AtanDown ^ 2)) = q11EdgeS003G022082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02AtanDown ^ 2) 3 q11EdgeS003G022082F02AtanP3 q11EdgeS003G022082F02AtanP4 q11EdgeS003G022082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15c27ae179a25a64 : q11EdgeS003G022082F02AtanP5 = N3.frac (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanP5_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP5 = N3.frac (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_15c27ae179a25a64
  have hBridge2 : q11EdgeS003G022082F02AtanP4 = N3.frac (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_743a57e24ede6efc
  have hBridge3 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge10 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805607010460092828625175244687538137268121993485211755239738619976141186528028187890625 : Int) * (5327590173447359290225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02AtanP4 * (q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F02AtanP4 * (q11EdgeS003G022082F02AtanDown ^ 2)) = q11EdgeS003G022082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02AtanDown ^ 2) 4 q11EdgeS003G022082F02AtanP4 q11EdgeS003G022082F02AtanP5 q11EdgeS003G022082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16398622bb24ddf9 : q11EdgeS003G022082F02AtanP6 = N3.frac (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanP6_exact : (q11EdgeS003G022082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G022082F02AtanP6 = N3.frac (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_16398622bb24ddf9
  have hBridge2 : q11EdgeS003G022082F02AtanP5 = N3.frac (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_15c27ae179a25a64
  have hBridge3 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72990343015 : Int) * (72990343015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5327590173447359290225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F02AtanDown ^ 2) = (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanDown) := pow_two q11EdgeS003G022082F02AtanDown
  have hBridge10 : (q11EdgeS003G022082F02AtanDown ^ 2) = N3.frac (5327590173447359290225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4291943992587494542850968012501569595702029561647869843563569135731347173554330490512659371031667939931640625 : Int) * (5327590173447359290225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F02AtanP5 * (q11EdgeS003G022082F02AtanDown ^ 2)) = N3.frac (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F02AtanP5 * (q11EdgeS003G022082F02AtanDown ^ 2)) = q11EdgeS003G022082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F02AtanDown ^ 2) 5 q11EdgeS003G022082F02AtanP5 q11EdgeS003G022082F02AtanP6 q11EdgeS003G022082F02AtanP5_exact hBridge19
def q11EdgeS003G022082F02AtanSeries : QI := ⟨((2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Rat) / (9009 * 2 ^ 520)), ((2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G022082F02AtanShifted : QI := ⟨((2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Rat) / (9009 * 2 ^ 520)), ((2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G022082F02AtanPositive : QI := ⟨((4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G022082F02AtanValue : QI := ⟨((827112710213 : Rat) / 549755813888), ((413556355107 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_35508f376c9b7186 : q11EdgeS003G022082F02AtanSeries.lo = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a276f99c60358b86 : q11EdgeS003G022082F02AtanSeries.hi = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanSeries_exact : atser q11EdgeS003G022082F02AtanRatio = q11EdgeS003G022082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082F02AtanRatio q11EdgeS003G022082F02AtanDown q11EdgeS003G022082F02AtanUp q11EdgeS003G022082F02AtanH0 q11EdgeS003G022082F02AtanP6 q11EdgeS003G022082F02AtanSeries
    q11EdgeS003G022082F02AtanDown_exact q11EdgeS003G022082F02AtanUp_exact q11EdgeS003G022082F02AtanH0_exact q11EdgeS003G022082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02AtanDown = N3.frac (72990343015) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082F02AtanUp = N3.frac (9123792877) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G022082F02AtanH0 = N3.frac (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36ba207ec9e0d463
  have hBridge7 : q11EdgeS003G022082F02AtanP6 = N3.frac (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_16398622bb24ddf9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72990343015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72990343015 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (72990343015 : Int) * (1786877392055699930749824127385363134261904921423415453451025514561105004632871663134841488683266135682935077107691117348593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (130424793771894173931341409208780710260111939062011716000242117811331931465586466836685610456644835934030962560065848749942420397627895 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanH0) = N3.frac (130424793771894173931341409208780710260111939062011716000242117811331931465586466836685610456644835934030962560065848749942420397627895) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72990343015 : Int) * (22865718639895561787393338806841573223164596829822389220243077162928208443107868760693838975915494381180884781123284810019775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) = N3.frac (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) / (13 : Rat)) = N3.frac (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((130424793771894173931341409208780710260111939062011716000242117811331931465586466836685610456644835934030962560065848749942420397627895 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanH0) - ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) / (13 : Rat))) = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((130424793771894173931341409208780710260111939062011716000242117811331931465586466836685610456644835934030962560065848749942420397627895 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1668976646810456318637966302237477258321023066412917770712380583801242976081862453488646256249248258535697940935381755286882514694974365234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2049760709213831064461548713470060485878207149369043978984706666319566928113758379460207854435948417137269516352058127560568347640976667515279351906247190355635 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanH0) + ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) / (13 : Rat))) = N3.frac (2049760709213831064461548713470060485878207149369043978984706666319566928113758379460207854435948417137269516352058127560568347640976667515279351906247190355635) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9123792877 : Int) * 1099511627776 - (72990343015 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G022082F02AtanUp - q11EdgeS003G022082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2049760709213831064461548713470060485878207149369043978984706666319566928113758379460207854435948417137269516352058127560568347640976667515279351906247190355635 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanH0) + ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F02AtanUp - q11EdgeS003G022082F02AtanDown)) = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082F02AtanSeries.lo = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35508f376c9b7186
  have hBridge52 : q11EdgeS003G022082F02AtanSeries.hi = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a276f99c60358b86
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanH0) - ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) / (13 : Rat))) = q11EdgeS003G022082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanH0) + ((q11EdgeS003G022082F02AtanDown * q11EdgeS003G022082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F02AtanUp - q11EdgeS003G022082F02AtanDown)) = q11EdgeS003G022082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_439dbb2a65bff29c : q11EdgeS003G022082F02AtanShifted.lo = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f660d44370be1e92 : q11EdgeS003G022082F02AtanShifted.hi = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanShifted_exact : atanS q11EdgeS003G022082F02AtanReduced = q11EdgeS003G022082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082F02AtanReduced q11EdgeS003G022082F02AtanRatio q11EdgeS003G022082F02AtanIndex q11EdgeS003G022082F02AtanSeries q11EdgeS003G022082F02AtanShifted
    q11EdgeS003G022082F02AtanIndex_exact q11EdgeS003G022082F02AtanRatio_exact q11EdgeS003G022082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02AtanSeries.lo = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35508f376c9b7186
  have hBridge5 : q11EdgeS003G022082F02AtanSeries.hi = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a276f99c60358b86
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G022082F02AtanSeries.lo) = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G022082F02AtanSeries.hi) = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G022082F02AtanShifted.lo = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_439dbb2a65bff29c
  have hBridge17 : q11EdgeS003G022082F02AtanShifted.hi = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f660d44370be1e92
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G022082F02AtanSeries.lo) = q11EdgeS003G022082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G022082F02AtanSeries.hi) = q11EdgeS003G022082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G022082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6d3d3e96f4ebc13c : q11EdgeS003G022082F02AtanPositive.lo = N3.frac (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_603fac688ca8ca80 : q11EdgeS003G022082F02AtanPositive.hi = N3.frac (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F02AtanPositive_exact : atanP q11EdgeS003G022082F02AtanMagnitude = q11EdgeS003G022082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082F02AtanMagnitude q11EdgeS003G022082F02AtanReduced q11EdgeS003G022082F02AtanShifted q11EdgeS003G022082F02AtanPositive
    q11EdgeS003G022082F02AtanReduced_exact q11EdgeS003G022082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02AtanMagnitude = N3.frac (24774397017896331478229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (24774397017896331478229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23129765264446331478228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082F02AtanShifted.lo = N3.frac (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_439dbb2a65bff29c
  have hBridge24 : q11EdgeS003G022082F02AtanShifted.hi = N3.frac (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f660d44370be1e92
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2049760709241954897151345487482577295321413784617533099651975391417657073163023353455235122907612254819768515520237008383041099906641758328174060068571558551219 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F02AtanShifted.hi) = N3.frac (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2049760709213828751259916234177602853656912248225563946046736618015536720754269230937443004974587881873558354893971797083222211201863839896113984671776975511885 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F02AtanShifted.lo) = N3.frac (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082F02AtanPositive.lo = N3.frac (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d3d3e96f4ebc13c
  have hBridge46 : q11EdgeS003G022082F02AtanPositive.hi = N3.frac (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_603fac688ca8ca80
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F02AtanShifted.hi) = q11EdgeS003G022082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F02AtanShifted.lo) = q11EdgeS003G022082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082F02AtanValue_exact : atanI q11EdgeS003G022082F02AtanArgument = q11EdgeS003G022082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082F02AtanArgument q11EdgeS003G022082F02AtanMagnitude q11EdgeS003G022082F02AtanPositive q11EdgeS003G022082F02AtanValue
    q11EdgeS003G022082F02AtanMagnitude_exact q11EdgeS003G022082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02AtanArgument = N3.frac (24774397017896331478229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (24774397017896331478229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24774397017896331478229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F02AtanPositive.lo = N3.frac (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d3d3e96f4ebc13c
  have hBridge10 : q11EdgeS003G022082F02AtanPositive.hi = N3.frac (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_603fac688ca8ca80
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1654225420426 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1350799634590128280906041487556711063044186446633611481401392918145748523414632472308456129328353550865564294591914996499492438270027793082281591087529867200112748749737951232 rfl
  have hInt13 : (4436794181373828235677273332250842934553628931044143156535673436215255292603467186614628606560049238598367573115807781626277915931049950124647562937157128218572491301165530557 : Int) * 1099511627776 < ((1654225420426 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1598197964063505929788841110315273013187786372646585587444104275372058413766338834185881896848053504311669519138603871472711388152160357519462079417738971199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G022082F02AtanPositive.lo) = N3.frac (1654225420426) 1099511627776 := root129_rdn_cert (1654225420426 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1654225420428 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1351042207573911891578709389060419855483962575052940153958857568406000645019317856895788281278168051016978594078740226336365569295415511965044849446840952505878453218101428223 rfl
  have hInt17 : (4436794181376510553987633445261751643027805471146079480878514549300963715120465565919256837063236235189948966370379965379701134169698607547400053493065159791830194944219218499 : Int) * 1099511627776 ≤ (1654225420428 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1597955391079722319116173208811564220748010244227256914886639625111806292161653449598549744898239004160255219651778641635838257126772638636698821058427885894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G022082F02AtanPositive.hi) = N3.frac (1654225420428) 1099511627776 := root129_rup_cert (1654225420428 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082F02AtanValue.lo = N3.frac (827112710213) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G022082F02AtanValue.hi = N3.frac (413556355107) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654225420426 : Int) * 549755813888 = (827112710213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082F02AtanPositive.lo) = q11EdgeS003G022082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654225420428 : Int) * 274877906944 = (413556355107 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082F02AtanPositive.hi) = q11EdgeS003G022082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082F02 : EV := ⟨⟨((910133134897 : Rat) / 274877906944), ((455066567475 : Rat) / 137438953472)⟩, ⟨((3479184821761 : Rat) / 2199023255552), ((434898102731 : Rat) / 274877906944)⟩, ⟨((827112710213 : Rat) / 549755813888), ((413556355107 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G022082F02AtU_exact : edge q11EdgeS003G022082F02U q11EdgeS003G022082Y = q11EdgeS003G022082F02 := by
  refine q11Edge082_exact q11EdgeS003G022082F02U q11EdgeS003G022082Y q11EdgeS003G022082F02LogArgument q11EdgeS003G022082F02AtanArgument q11EdgeS003G022082F02LogValue q11EdgeS003G022082F02AtanValue q11EdgeS003G022082F02
    q11EdgeS003G022082F02LogArgument_exact q11EdgeS003G022082F02AtanArgument_exact q11EdgeS003G022082F02LogValue_exact q11EdgeS003G022082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F02U = N3.frac (24774397017896331478229) (5103156446461967605000) := rfl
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
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (24774397017896331478229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24774397017896331478229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082F02LogValue.lo = N3.frac (3479184821761) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082F02LogValue.hi = N3.frac (434898102731) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3479184821761 : Int) * (2199023255552 : Int) = (3479184821761 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) = N3.frac (3479184821761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (434898102731 : Int) * (274877906944 : Int) = (434898102731 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) = N3.frac (434898102731) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082F02AtanValue.lo = N3.frac (827112710213) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G022082F02AtanValue.hi = N3.frac (413556355107) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3479184821761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1280161566209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) - (1 : Rat)) = N3.frac (1280161566209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24774397017896331478229 : Int) * (1280161566209 : Int) * (11221959702489971594898660392960000 : Int) = (31715230888313746707565064825563861 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) - (1 : Rat))) = N3.frac (31715230888313746707565064825563861) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (827112710213 : Int) * (4383578008785145154257289216 : Int) = (2125462229528731114038828125 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.lo) = N3.frac (2125462229528731114038828125) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31715230888313746707565064825563861 : Int) * 4383578008785145154257289216 + (2125462229528731114038828125 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (37156414195907298359504464825563861 : Int) * 11221959702489971594898660392960000 * 4383578008785145154257289216 := rfl
  have hBridge57 : ((q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.lo)) = N3.frac (37156414195907298359504464825563861) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((434898102731 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (160020195787 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) - (1 : Rat)) = N3.frac (160020195787) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24774397017896331478229 : Int) * (160020195787 : Int) * (1402744962811246449362332549120000 : Int) = (3964403861308639906015255708021223 : Int) * 5103156446461967605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) - (1 : Rat))) = N3.frac (3964403861308639906015255708021223) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (413556355107 : Int) * (2191789004392572577128644608 : Int) = (1062731114765650425576796875 : Int) * 1020631289292393521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.hi) = N3.frac (1062731114765650425576796875) (2191789004392572577128644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3964403861308639906015255708021223 : Int) * 2191789004392572577128644608 + (1062731114765650425576796875 : Int) * 1402744962811246449362332549120000) * (1402744962811246449362332549120000 : Int) = (4644551774758656178384405708021223 : Int) * 1402744962811246449362332549120000 * 2191789004392572577128644608 := rfl
  have hBridge77 : ((q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.hi)) = N3.frac (4644551774758656178384405708021223) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3640532539588 : Int) * 11221959702489971594898660392960000 ≤ (37156414195907298359504464825563861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294558978845695213637868648923136 rfl
  have hInt80 : (37156414195907298359504464825563861 : Int) * 1099511627776 < ((3640532539588 : Int)+1) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9927400723644276381260791744036863 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.lo))) = N3.frac (3640532539588) 1099511627776 := root129_rdn_cert (3640532539588 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1402744962811246449362332549120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3640532539800 : Int)-1) * 1402744962811246449362332549120000 < (4644551774758656178384405708021223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1318924903783986830121158257410047 rfl
  have hInt84 : (4644551774758656178384405708021223 : Int) * 1099511627776 ≤ (3640532539800 : Int) * 1402744962811246449362332549120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83820059027259619241174291709952 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.hi))) = N3.frac (3640532539800) 1099511627776 := root129_rup_cert (3640532539800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082F02.g.lo = N3.frac (910133134897) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3640532539588 : Int) * 274877906944 = (910133134897 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.lo))) = q11EdgeS003G022082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082F02.g.hi = N3.frac (455066567475) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3640532539800 : Int) * 137438953472 = (455066567475 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F02AtanValue.hi))) = q11EdgeS003G022082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082F02.l.lo = N3.frac (3479184821761) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3479184821761 : Int) * 2199023255552 = (3479184821761 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.lo) = q11EdgeS003G022082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082F02.l.hi = N3.frac (434898102731) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (434898102731 : Int) * 274877906944 = (434898102731 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F02LogValue.hi) = q11EdgeS003G022082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082F02.a.lo = N3.frac (827112710213) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (827112710213 : Int) * 549755813888 = (827112710213 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G022082F02AtanValue.lo = q11EdgeS003G022082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082F02.a.hi = N3.frac (413556355107) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (413556355107 : Int) * 274877906944 = (413556355107 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G022082F02AtanValue.hi = q11EdgeS003G022082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082F02_exact : edge (q11EdgeS003G022082X + frequencyEdge 2) q11EdgeS003G022082Y = q11EdgeS003G022082F02 := by
  rw [q11EdgeS003G022082F02U_exact]
  exact q11EdgeS003G022082F02AtU_exact

end Li2Lean.P0.Q11Data
end
