/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082P03U : Rat := ((8868208598042391 : Rat) / 5050040508201250)
def q11EdgeS003G008082P03LogArgument : Rat := ((79957210883683865690357432996881 : Rat) / 25502909134473539368510501562500)
def q11EdgeS003G008082P03AtanArgument : Rat := ((8868208598042391 : Rat) / 1145463725000000)
theorem q11EdgeS003G008082P03U_exact : q11EdgeS003G008082X - pinnedEdge 3 = q11EdgeS003G008082P03U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (20 : Int) * 20200162032805000) * (5050040508201250 : Int) = (8868208598042391 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 3) = N3.frac (8868208598042391) (5050040508201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P03U = N3.frac (8868208598042391) (5050040508201250) := rfl
  have hInt9 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8868208598042391 : Int) * 5050040508201250 = (8868208598042391 : Int) * 5050040508201250 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 3) = q11EdgeS003G008082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P03LogArgument_exact : q11EdgeS003G008082P03U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P03LogArgument := by
  have hBridge1 : q11EdgeS003G008082P03U = N3.frac (8868208598042391) (5050040508201250) := rfl
  have hInt2 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8868208598042391 : Int) * (8868208598042391 : Int) * (25502909134473539368510501562500 : Int) = (78645123738392990065357432996881 : Int) * 5050040508201250 * 5050040508201250 := rfl
  have hBridge6 : (q11EdgeS003G008082P03U * q11EdgeS003G008082P03U) = N3.frac (78645123738392990065357432996881) (25502909134473539368510501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03U ^ 2) = (q11EdgeS003G008082P03U * q11EdgeS003G008082P03U) := pow_two q11EdgeS003G008082P03U
  have hBridge8 : (q11EdgeS003G008082P03U ^ 2) = N3.frac (78645123738392990065357432996881) (25502909134473539368510501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((78645123738392990065357432996881 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 25502909134473539368510501562500) * (25502909134473539368510501562500 : Int) = (79957210883683865690357432996881 : Int) * 25502909134473539368510501562500 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P03U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (79957210883683865690357432996881) (25502909134473539368510501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P03LogArgument = N3.frac (79957210883683865690357432996881) (25502909134473539368510501562500) := rfl
  have hInt23 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79957210883683865690357432996881 : Int) * 25502909134473539368510501562500 = (79957210883683865690357432996881 : Int) * 25502909134473539368510501562500 := rfl
  have hBridge26 : ((q11EdgeS003G008082P03U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P03AtanArgument_exact : q11EdgeS003G008082P03U / q11EdgeS003G008082Y = q11EdgeS003G008082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P03U = N3.frac (8868208598042391) (5050040508201250) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145463725000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8868208598042391 : Int) * 4040032406561 * (1145463725000000 : Int) = (8868208598042391 : Int) * 5050040508201250 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P03U / q11EdgeS003G008082Y) = N3.frac (8868208598042391) (1145463725000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P03AtanArgument = N3.frac (8868208598042391) (1145463725000000) := rfl
  have hInt10 : (1145463725000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1145463725000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8868208598042391 : Int) * 1145463725000000 = (8868208598042391 : Int) * 1145463725000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P03U / q11EdgeS003G008082Y) = q11EdgeS003G008082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P03LogK : Int := 2
def q11EdgeS003G008082P03LogDown : Rat := ((861802496997 : Rat) / 1099511627776)
def q11EdgeS003G008082P03LogUp : Rat := ((430901248499 : Rat) / 549755813888)
def q11EdgeS003G008082P03LogY : Rat := ((-237709130779 : Rat) / 1961314124773)
theorem q11EdgeS003G008082P03LogK_exact : logRed q11EdgeS003G008082P03LogArgument = q11EdgeS003G008082P03LogK := by
  have hBridge1 : q11EdgeS003G008082P03LogArgument = N3.frac (79957210883683865690357432996881) (25502909134473539368510501562500) := rfl
  have hInt2 : (25502909134473539368510501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4766807553008805797598953000521 : Int) * 79957210883683865690357432996881 + (-14944986658116409023008738668278 : Int) * 25502909134473539368510501562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P03LogArgument.num = (79957210883683865690357432996881 : Int) ∧ q11EdgeS003G008082P03LogArgument.den = (25502909134473539368510501562500 : Nat) := N3.canonical hInt2 (4766807553008805797598953000521) (-14944986658116409023008738668278) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 105 ≤ 79957210883683865690357432996881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79957210883683865690357432996881 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79957210883683865690357432996881 = 105 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 104 ≤ 25502909134473539368510501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25502909134473539368510501562500 : Nat) < 2 ^ (104 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25502909134473539368510501562500 = 104 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51005818268947078737021003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79957210883683865690357432996881 : Int) * 1 * (51005818268947078737021003125000 : Int) = (79957210883683865690357432996881 : Int) * 25502909134473539368510501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P03LogArgument / pow2z (1 : Int)) = N3.frac (79957210883683865690357432996881) (51005818268947078737021003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51005818268947078737021003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51005818268947078737021003124999 rfl
  have hInt41 : (4 : Int) * 51005818268947078737021003125000 < (79957210883683865690357432996881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35848359575263282122988286490642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G008082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (105 : Int) - 104 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79957210883683865690357432996881 : Int) - (Nat.log2 25502909134473539368510501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G008082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G008082P03LogDown_exact : rdn (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK) = q11EdgeS003G008082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogArgument = N3.frac (79957210883683865690357432996881) (25502909134473539368510501562500) := rfl
  have hInt10 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79957210883683865690357432996881 : Int) * 1 * (102011636537894157474042006250000 : Int) = (79957210883683865690357432996881 : Int) * 25502909134473539368510501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK) = N3.frac (79957210883683865690357432996881) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102011636537894157474042006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (861802496997 : Int) * 102011636537894157474042006250000 ≤ (79957210883683865690357432996881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40565441366127944944002009716656 rfl
  have hInt18 : (79957210883683865690357432996881 : Int) * 1099511627776 < ((861802496997 : Int)+1) * 102011636537894157474042006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61446195171766212530039996533343 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK)) = N3.frac (861802496997) 1099511627776 := root129_rdn_cert (861802496997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P03LogDown = N3.frac (861802496997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861802496997 : Int) * 1099511627776 = (861802496997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK)) = q11EdgeS003G008082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P03LogUp_exact : rup (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK) = q11EdgeS003G008082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogArgument = N3.frac (79957210883683865690357432996881) (25502909134473539368510501562500) := rfl
  have hInt10 : (25502909134473539368510501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79957210883683865690357432996881 : Int) * 1 * (102011636537894157474042006250000 : Int) = (79957210883683865690357432996881 : Int) * 25502909134473539368510501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK) = N3.frac (79957210883683865690357432996881) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102011636537894157474042006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((861802496998 : Int)-1) * 102011636537894157474042006250000 < (79957210883683865690357432996881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40565441366127944944002009716655 rfl
  have hInt18 : (79957210883683865690357432996881 : Int) * 1099511627776 ≤ (861802496998 : Int) * 102011636537894157474042006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61446195171766212530039996533344 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK)) = N3.frac (861802496998) 1099511627776 := root129_rup_cert (861802496998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P03LogUp = N3.frac (430901248499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861802496998 : Int) * 549755813888 = (430901248499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P03LogArgument / pow2z q11EdgeS003G008082P03LogK)) = q11EdgeS003G008082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P03LogY_exact : logCoordinate q11EdgeS003G008082P03LogDown = q11EdgeS003G008082P03LogY := by
  have hBridge1 : q11EdgeS003G008082P03LogDown = N3.frac (861802496997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((861802496997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-237709130779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P03LogDown - (1 : Rat)) = N3.frac (-237709130779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((861802496997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1961314124773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P03LogDown + (1 : Rat)) = N3.frac (1961314124773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-237709130779 : Int) * 1099511627776 * (1961314124773 : Int) = (-237709130779 : Int) * 1099511627776 * (1961314124773 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P03LogDown - (1 : Rat)) / (q11EdgeS003G008082P03LogDown + (1 : Rat))) = N3.frac (-237709130779) (1961314124773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P03LogDown = ((q11EdgeS003G008082P03LogDown - (1 : Rat)) / (q11EdgeS003G008082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P03LogDown = N3.frac (-237709130779) (1961314124773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt23 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-237709130779 : Int) * 1961314124773 = (-237709130779 : Int) * 1961314124773 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P03LogDown = q11EdgeS003G008082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P03LogH0 : Rat := ((2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252 : Rat) / 2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785)
def q11EdgeS003G008082P03LogH1 : Rat := ((255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387 : Rat) / 758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665)
def q11EdgeS003G008082P03LogH2 : Rat := ((39865875048407384677636553832567182439971062073653025894254744109187129965152 : Rat) / 197235994822769302200712189220751772727656525956950832152496908725584345050385)
def q11EdgeS003G008082P03LogH3 : Rat := ((1481891547844680294305553852134184471832278555772415 : Rat) / 10254674001620506209555031705771381925082363706323813)
def q11EdgeS003G008082P03LogH4 : Rat := ((42822834734076238661638388 : Rat) / 380828556507373822217851371)
def q11EdgeS003G008082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P03LogP1 : Rat := ((56505630855707725146841 : Rat) / 3846753096034079012301529)
def q11EdgeS003G008082P03LogP2 : Rat := ((3192886318401508942813897305641581115012279281 : Rat) / 14797509381847772308160218911647015764909615737841)
def q11EdgeS003G008082P03LogP3 : Rat := ((180416055671835343936160713913411231565793834096688293118663826901321 : Rat) / 56922365028216248831374369183478145087346760737936748095958703816907458889)
def q11EdgeS003G008082P03LogP4 : Rat := ((10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961 : Rat) / 218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281)
def q11EdgeS003G008082P03LogP5 : Rat := ((576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201 : Rat) / 842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649)
def q11EdgeS003G008082P03LogP6 : Rat := ((32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041 : Rat) / 3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321)
theorem q11EdgeS003G008082P03LogH6_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 6 0 = q11EdgeS003G008082P03LogH6 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P03LogH5_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 5 1 = q11EdgeS003G008082P03LogH5 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56505630855707725146841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3846753096034079012301529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH6)) = q11EdgeS003G008082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 5 0 q11EdgeS003G008082P03LogH6 q11EdgeS003G008082P03LogH5 q11EdgeS003G008082P03LogH6_exact hBridge32
theorem q11EdgeS003G008082P03LogH4_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 4 2 = q11EdgeS003G008082P03LogH4 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH4 = N3.frac (42822834734076238661638388) (380828556507373822217851371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42314284056374869135316819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56505630855707725146841 : Int) * (1 : Int) * (42314284056374869135316819 : Int) = (56505630855707725146841 : Int) * 3846753096034079012301529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH5) = N3.frac (56505630855707725146841) (42314284056374869135316819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42314284056374869135316819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380828556507373822217851371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42314284056374869135316819 + (56505630855707725146841 : Int) * 9) * (380828556507373822217851371 : Int) = (42822834734076238661638388 : Int) * 9 * 42314284056374869135316819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH5)) = N3.frac (42822834734076238661638388) (380828556507373822217851371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380828556507373822217851371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380828556507373822217851371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42822834734076238661638388 : Int) * 380828556507373822217851371 = (42822834734076238661638388 : Int) * 380828556507373822217851371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH5)) = q11EdgeS003G008082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 4 1 q11EdgeS003G008082P03LogH5 q11EdgeS003G008082P03LogH4 q11EdgeS003G008082P03LogH5_exact hBridge32
theorem q11EdgeS003G008082P03LogH3_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 3 3 = q11EdgeS003G008082P03LogH3 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH3 = N3.frac (1481891547844680294305553852134184471832278555772415) (10254674001620506209555031705771381925082363706323813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P03LogH4 = N3.frac (42822834734076238661638388) (380828556507373822217851371) := rfl
  have hInt19 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380828556507373822217851371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1464953428802929458507861672253054560726051958046259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56505630855707725146841 : Int) * (42822834734076238661638388 : Int) * (1464953428802929458507861672253054560726051958046259 : Int) = (2419731291678690828241739983018558729460942532308 : Int) * 3846753096034079012301529 * 380828556507373822217851371 := rfl
  have hBridge23 : ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH4) = N3.frac (2419731291678690828241739983018558729460942532308) (1464953428802929458507861672253054560726051958046259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1464953428802929458507861672253054560726051958046259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10254674001620506209555031705771381925082363706323813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1464953428802929458507861672253054560726051958046259 + (2419731291678690828241739983018558729460942532308 : Int) * 7) * (10254674001620506209555031705771381925082363706323813 : Int) = (1481891547844680294305553852134184471832278555772415 : Int) * 7 * 1464953428802929458507861672253054560726051958046259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH4)) = N3.frac (1481891547844680294305553852134184471832278555772415) (10254674001620506209555031705771381925082363706323813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10254674001620506209555031705771381925082363706323813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10254674001620506209555031705771381925082363706323813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1481891547844680294305553852134184471832278555772415 : Int) * 10254674001620506209555031705771381925082363706323813 = (1481891547844680294305553852134184471832278555772415 : Int) * 10254674001620506209555031705771381925082363706323813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH4)) = q11EdgeS003G008082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 3 2 q11EdgeS003G008082P03LogH4 q11EdgeS003G008082P03LogH3 q11EdgeS003G008082P03LogH4_exact hBridge32
theorem q11EdgeS003G008082P03LogH2_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 2 4 = q11EdgeS003G008082P03LogH2 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH2 = N3.frac (39865875048407384677636553832567182439971062073653025894254744109187129965152) (197235994822769302200712189220751772727656525956950832152496908725584345050385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P03LogH3 = N3.frac (1481891547844680294305553852134184471832278555772415) (10254674001620506209555031705771381925082363706323813) := rfl
  have hInt19 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10254674001620506209555031705771381925082363706323813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39447198964553860440142437844150354545531305191390166430499381745116869010077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56505630855707725146841 : Int) * (1481891547844680294305553852134184471832278555772415 : Int) * (39447198964553860440142437844150354545531305191390166430499381745116869010077 : Int) = (83735216770704847498823197683365578887951376452571892751072472814052191015 : Int) * 3846753096034079012301529 * 10254674001620506209555031705771381925082363706323813 := rfl
  have hBridge23 : ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH3) = N3.frac (83735216770704847498823197683365578887951376452571892751072472814052191015) (39447198964553860440142437844150354545531305191390166430499381745116869010077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39447198964553860440142437844150354545531305191390166430499381745116869010077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197235994822769302200712189220751772727656525956950832152496908725584345050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39447198964553860440142437844150354545531305191390166430499381745116869010077 + (83735216770704847498823197683365578887951376452571892751072472814052191015 : Int) * 5) * (197235994822769302200712189220751772727656525956950832152496908725584345050385 : Int) = (39865875048407384677636553832567182439971062073653025894254744109187129965152 : Int) * 5 * 39447198964553860440142437844150354545531305191390166430499381745116869010077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH3)) = N3.frac (39865875048407384677636553832567182439971062073653025894254744109187129965152) (197235994822769302200712189220751772727656525956950832152496908725584345050385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197235994822769302200712189220751772727656525956950832152496908725584345050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197235994822769302200712189220751772727656525956950832152496908725584345050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39865875048407384677636553832567182439971062073653025894254744109187129965152 : Int) * 197235994822769302200712189220751772727656525956950832152496908725584345050385 = (39865875048407384677636553832567182439971062073653025894254744109187129965152 : Int) * 197235994822769302200712189220751772727656525956950832152496908725584345050385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH3)) = q11EdgeS003G008082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 2 3 q11EdgeS003G008082P03LogH3 q11EdgeS003G008082P03LogH2 q11EdgeS003G008082P03LogH3_exact hBridge32
theorem q11EdgeS003G008082P03LogH1_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 1 5 = q11EdgeS003G008082P03LogH1 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH1 = N3.frac (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387) (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P03LogH2 = N3.frac (39865875048407384677636553832567182439971062073653025894254744109187129965152) (197235994822769302200712189220751772727656525956950832152496908725584345050385) := rfl
  have hInt19 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197235994822769302200712189220751772727656525956950832152496908725584345050385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56505630855707725146841 : Int) * (39865875048407384677636553832567182439971062073653025894254744109187129965152 : Int) * (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) = (2252646419225077016523093359021545791450425840936454859108381649674509194040723267256694550412884832 : Int) * 3846753096034079012301529 * 197235994822769302200712189220751772727656525956950832152496908725584345050385 := rfl
  have hBridge23 : ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH2) = N3.frac (2252646419225077016523093359021545791450425840936454859108381649674509194040723267256694550412884832) (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 + (2252646419225077016523093359021545791450425840936454859108381649674509194040723267256694550412884832 : Int) * 3) * (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) = (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387 : Int) * 3 * 758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH2)) = N3.frac (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387) (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387 : Int) * 758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 = (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387 : Int) * 758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH2)) = q11EdgeS003G008082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 1 4 q11EdgeS003G008082P03LogH2 q11EdgeS003G008082P03LogH1 q11EdgeS003G008082P03LogH2_exact hBridge32
theorem q11EdgeS003G008082P03LogH0_exact : hsum (q11EdgeS003G008082P03LogY ^ 2) 0 6 = q11EdgeS003G008082P03LogH0 := by
  have hBridge1 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt2 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge6 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge8 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P03LogH0 = N3.frac (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252) (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P03LogH1 = N3.frac (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387) (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665) := rfl
  have hInt19 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56505630855707725146841 : Int) * (255158704330508207825929324190924616196743733195888493879493918742400958921451759512277005549852064387 : Int) * (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) = (14417903556520368937449652714031769480276065458518886664418716937223801584614304304396542971590451112406550685099116561651467 : Int) * 3846753096034079012301529 * 758718173733849392428218692495709211215879922064856117061156611278179349182233108735060932998317538665 := rfl
  have hBridge23 : ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH1) = N3.frac (14417903556520368937449652714031769480276065458518886664418716937223801584614304304396542971590451112406550685099116561651467) (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 + (14417903556520368937449652714031769480276065458518886664418716937223801584614304304396542971590451112406550685099116561651467 : Int) * 1) * (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) = (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252 : Int) * 1 * 2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH1)) = N3.frac (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252) (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252 : Int) * 2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 = (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252 : Int) * 2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P03LogY ^ 2) * q11EdgeS003G008082P03LogH1)) = q11EdgeS003G008082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 0 5 q11EdgeS003G008082P03LogH1 q11EdgeS003G008082P03LogH0 q11EdgeS003G008082P03LogH1_exact hBridge32
theorem q11EdgeS003G008082P03LogP0_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P03LogP0 := by
  have hBridge1 : q11EdgeS003G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P03LogP1_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P03LogP1 := by
  have hBridge1 : q11EdgeS003G008082P03LogP1 = N3.frac (56505630855707725146841) (3846753096034079012301529) := rfl
  have hBridge2 : q11EdgeS003G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt4 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge8 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge10 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56505630855707725146841 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1 * 3846753096034079012301529 := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogP0 * (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56505630855707725146841 : Int) * 3846753096034079012301529 = (56505630855707725146841 : Int) * 3846753096034079012301529 := rfl
  have hBridge19 : (q11EdgeS003G008082P03LogP0 * (q11EdgeS003G008082P03LogY ^ 2)) = q11EdgeS003G008082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 0 q11EdgeS003G008082P03LogP0 q11EdgeS003G008082P03LogP1 q11EdgeS003G008082P03LogP0_exact hBridge19
theorem q11EdgeS003G008082P03LogP2_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P03LogP2 := by
  have hBridge1 : q11EdgeS003G008082P03LogP2 = N3.frac (3192886318401508942813897305641581115012279281) (14797509381847772308160218911647015764909615737841) := rfl
  have hBridge2 : q11EdgeS003G008082P03LogP1 = N3.frac (56505630855707725146841) (3846753096034079012301529) := rfl
  have hBridge3 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt4 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge8 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge10 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge9.trans hBridge8
  have hInt11 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14797509381847772308160218911647015764909615737841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56505630855707725146841 : Int) * (56505630855707725146841 : Int) * (14797509381847772308160218911647015764909615737841 : Int) = (3192886318401508942813897305641581115012279281 : Int) * 3846753096034079012301529 * 3846753096034079012301529 := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogP1 * (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (3192886318401508942813897305641581115012279281) (14797509381847772308160218911647015764909615737841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14797509381847772308160218911647015764909615737841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14797509381847772308160218911647015764909615737841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3192886318401508942813897305641581115012279281 : Int) * 14797509381847772308160218911647015764909615737841 = (3192886318401508942813897305641581115012279281 : Int) * 14797509381847772308160218911647015764909615737841 := rfl
  have hBridge19 : (q11EdgeS003G008082P03LogP1 * (q11EdgeS003G008082P03LogY ^ 2)) = q11EdgeS003G008082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 1 q11EdgeS003G008082P03LogP1 q11EdgeS003G008082P03LogP2 q11EdgeS003G008082P03LogP1_exact hBridge19
theorem q11EdgeS003G008082P03LogP3_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P03LogP3 := by
  have hBridge1 : q11EdgeS003G008082P03LogP3 = N3.frac (180416055671835343936160713913411231565793834096688293118663826901321) (56922365028216248831374369183478145087346760737936748095958703816907458889) := rfl
  have hBridge2 : q11EdgeS003G008082P03LogP2 = N3.frac (3192886318401508942813897305641581115012279281) (14797509381847772308160218911647015764909615737841) := rfl
  have hBridge3 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt4 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge8 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge10 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge9.trans hBridge8
  have hInt11 : (14797509381847772308160218911647015764909615737841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56922365028216248831374369183478145087346760737936748095958703816907458889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3192886318401508942813897305641581115012279281 : Int) * (56505630855707725146841 : Int) * (56922365028216248831374369183478145087346760737936748095958703816907458889 : Int) = (180416055671835343936160713913411231565793834096688293118663826901321 : Int) * 14797509381847772308160218911647015764909615737841 * 3846753096034079012301529 := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogP2 * (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (180416055671835343936160713913411231565793834096688293118663826901321) (56922365028216248831374369183478145087346760737936748095958703816907458889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56922365028216248831374369183478145087346760737936748095958703816907458889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56922365028216248831374369183478145087346760737936748095958703816907458889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180416055671835343936160713913411231565793834096688293118663826901321 : Int) * 56922365028216248831374369183478145087346760737936748095958703816907458889 = (180416055671835343936160713913411231565793834096688293118663826901321 : Int) * 56922365028216248831374369183478145087346760737936748095958703816907458889 := rfl
  have hBridge19 : (q11EdgeS003G008082P03LogP2 * (q11EdgeS003G008082P03LogY ^ 2)) = q11EdgeS003G008082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 2 q11EdgeS003G008082P03LogP2 q11EdgeS003G008082P03LogP3 q11EdgeS003G008082P03LogP2_exact hBridge19
theorem q11EdgeS003G008082P03LogP4_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P03LogP4 := by
  have hBridge1 : q11EdgeS003G008082P03LogP4 = N3.frac (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961) (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281) := rfl
  have hBridge2 : q11EdgeS003G008082P03LogP3 = N3.frac (180416055671835343936160713913411231565793834096688293118663826901321) (56922365028216248831374369183478145087346760737936748095958703816907458889) := rfl
  have hBridge3 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt4 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge8 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge10 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge9.trans hBridge8
  have hInt11 : (56922365028216248831374369183478145087346760737936748095958703816907458889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (180416055671835343936160713913411231565793834096688293118663826901321 : Int) * (56505630855707725146841 : Int) * (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 : Int) = (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961 : Int) * 56922365028216248831374369183478145087346760737936748095958703816907458889 * 3846753096034079012301529 := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogP3 * (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961) (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961 : Int) * 218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 = (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961 : Int) * 218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 := rfl
  have hBridge19 : (q11EdgeS003G008082P03LogP3 * (q11EdgeS003G008082P03LogY ^ 2)) = q11EdgeS003G008082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 3 q11EdgeS003G008082P03LogP3 q11EdgeS003G008082P03LogP4 q11EdgeS003G008082P03LogP3_exact hBridge19
theorem q11EdgeS003G008082P03LogP5_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P03LogP5 := by
  have hBridge1 : q11EdgeS003G008082P03LogP5 = N3.frac (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201) (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649) := rfl
  have hBridge2 : q11EdgeS003G008082P03LogP4 = N3.frac (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961) (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281) := rfl
  have hBridge3 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt4 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge8 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge10 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge9.trans hBridge8
  have hInt11 : (218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10194523042235541944291483686039670564851814390121701164552066028566874944590907410741876961 : Int) * (56505630855707725146841 : Int) * (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 : Int) = (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201 : Int) * 218966283905872840527624442278703957060860006367923843307693105707988268162260637441576026839341281 * 3846753096034079012301529 := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogP4 * (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201) (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201 : Int) * 842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 = (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201 : Int) * 842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 := rfl
  have hBridge19 : (q11EdgeS003G008082P03LogP4 * (q11EdgeS003G008082P03LogY ^ 2)) = q11EdgeS003G008082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 4 q11EdgeS003G008082P03LogP4 q11EdgeS003G008082P03LogP5 q11EdgeS003G008082P03LogP4_exact hBridge19
theorem q11EdgeS003G008082P03LogP6_exact : (q11EdgeS003G008082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P03LogP6 := by
  have hBridge1 : q11EdgeS003G008082P03LogP6 = N3.frac (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041) (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321) := rfl
  have hBridge2 : q11EdgeS003G008082P03LogP5 = N3.frac (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201) (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649) := rfl
  have hBridge3 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hInt4 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge8 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge10 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge9.trans hBridge8
  have hInt11 : (842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (576047955774568027382043658651045246756734143497454820281456812254329051934059812411813444934035961627971679830201 : Int) * (56505630855707725146841 : Int) * (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 : Int) = (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041 : Int) * 842309230541993476564801928883546673122677619871370617692023944931341844075319532594900993084812573752047187384134109118649 * 3846753096034079012301529 := rfl
  have hBridge15 : (q11EdgeS003G008082P03LogP5 * (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041) (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041 : Int) * 3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 = (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041 : Int) * 3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 := rfl
  have hBridge19 : (q11EdgeS003G008082P03LogP5 * (q11EdgeS003G008082P03LogY ^ 2)) = q11EdgeS003G008082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03LogY ^ 2) 5 q11EdgeS003G008082P03LogP5 q11EdgeS003G008082P03LogP6 q11EdgeS003G008082P03LogP5_exact hBridge19
def q11EdgeS003G008082P03LogPositive : QI := ⟨((628205472795 : Rat) / 549755813888), ((628205472799 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P03LogPositive_exact : logPos q11EdgeS003G008082P03LogArgument q11EdgeS003G008082P03LogK = q11EdgeS003G008082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P03LogArgument q11EdgeS003G008082P03LogK q11EdgeS003G008082P03LogDown q11EdgeS003G008082P03LogUp q11EdgeS003G008082P03LogY q11EdgeS003G008082P03LogH0 q11EdgeS003G008082P03LogP6 q11EdgeS003G008082P03LogPositive
    q11EdgeS003G008082P03LogDown_exact q11EdgeS003G008082P03LogUp_exact q11EdgeS003G008082P03LogY_exact q11EdgeS003G008082P03LogH0_exact q11EdgeS003G008082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P03LogDown = N3.frac (861802496997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P03LogUp = N3.frac (430901248499) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P03LogY = N3.frac (-237709130779) (1961314124773) := rfl
  have hBridge7 : q11EdgeS003G008082P03LogH0 = N3.frac (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252) (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785) := rfl
  have hBridge8 : q11EdgeS003G008082P03LogP6 = N3.frac (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041) (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (861802496997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 861802496996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1961314124773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961314124772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-237709130779 : Int) * 1 < (0 : Int) * 1961314124773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237709130778 rfl
  have hBridge16 : q11EdgeS003G008082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082P03LogY) = N3.frac (237709130779) (1961314124773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-237709130779) (1961314124773))
  have hInt18 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-237709130779 : Int) * (2933019387384527765234488336295520991850354018312818076967281686124323291305596484745728484010466019163250054971123804657770252 : Int) * (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) = (-697205489133131173307281597533622131843695596536569833189850850031058394905837748447025050767269277354012527467809807549993958171203786308 : Int) * 1961314124773 * 2918601483828007396297038683581489222370077952854299190302862969187099489720982180441331941038875568050843504286024688096118785 := rfl
  have hBridge22 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0) = N3.frac (-697205489133131173307281597533622131843695596536569833189850850031058394905837748447025050767269277354012527467809807549993958171203786308) (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-697205489133131173307281597533622131843695596536569833189850850031058394905837748447025050767269277354012527467809807549993958171203786308 : Int) * (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) = (-1394410978266262346614563195067244263687391193073139666379701700062116789811675496894050101534538554708025054935619615099987916342407572616 : Int) * 1 * 5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) = N3.frac (-1394410978266262346614563195067244263687391193073139666379701700062116789811675496894050101534538554708025054935619615099987916342407572616) (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6354963023990205154370914723228913636026282443201703803566766865090203229333189991877400806189974526959116394506133144960485778629066708748500233068824983174133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237709130779 : Int) * (32549953144182790176423305062301890530263889375080825457576700412861615071690202358150442556356933457724151251381517684972673440671545041 : Int) * (6354963023990205154370914723228913636026282443201703803566766865090203229333189991877400806189974526959116394506133144960485778629066708748500233068824983174133 : Int) = (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * 1961314124773 * 3240155640405496230616787286727425343002313816540340798249961222449741153436745495170255827119800404086373000670527377205676063366318322483225114321 := rfl
  have hBridge32 : ((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) = N3.frac (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939) (6354963023990205154370914723228913636026282443201703803566766865090203229333189991877400806189974526959116394506133144960485778629066708748500233068824983174133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1961314124773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-237709130779 : Int) * (-237709130779 : Int) * (3846753096034079012301529 : Int) = (56505630855707725146841 : Int) * 1961314124773 * 1961314124773 := rfl
  have hBridge37 : (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) = N3.frac (56505630855707725146841) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082P03LogY ^ 2) = (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogY) := pow_two q11EdgeS003G008082P03LogY
  have hBridge39 : (q11EdgeS003G008082P03LogY ^ 2) = N3.frac (56505630855707725146841) (3846753096034079012301529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3846753096034079012301529 - (56505630855707725146841 : Int) * 1) * (3846753096034079012301529 : Int) = (3790247465178371287154688 : Int) * 1 * 3846753096034079012301529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2)) = N3.frac (3790247465178371287154688) (3846753096034079012301529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6354963023990205154370914723228913636026282443201703803566766865090203229333189991877400806189974526959116394506133144960485778629066708748500233068824983174133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3846753096034079012301529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6261613857622995876809587665734288741469914945433436678231696557507060621215914118738591516391468454995560224584328611229739537771978114572682689016236685131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3790247465178371287154688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * 3846753096034079012301529 * (6261613857622995876809587665734288741469914945433436678231696557507060621215914118738591516391468454995560224584328611229739537771978114572682689016236685131776 : Int) = (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * 6354963023990205154370914723228913636026282443201703803566766865090203229333189991877400806189974526959116394506133144960485778629066708748500233068824983174133 * (3790247465178371287154688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))) = N3.frac (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939) (6261613857622995876809587665734288741469914945433436678231696557507060621215914118738591516391468454995560224584328611229739537771978114572682689016236685131776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6261613857622995876809587665734288741469914945433436678231696557507060621215914118738591516391468454995560224584328611229739537771978114572682689016236685131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * (3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 : Int) = (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * 1 * 6261613857622995876809587665734288741469914945433436678231696557507060621215914118738591516391468454995560224584328611229739537771978114572682689016236685131776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2)))) = N3.frac (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939) (3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G008082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G008082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G008082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G008082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((430901248499 : Int) * 1099511627776 - (861802496997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G008082P03LogUp - q11EdgeS003G008082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (861802496997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (861802496997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (861802496997 : Int) = (1 : Int) * 1099511627776 * (861802496997 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082P03LogUp - q11EdgeS003G008082P03LogDown) / q11EdgeS003G008082P03LogDown) = N3.frac (1) (861802496997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1394410978266262346614563195067244263687391193073139666379701700062116789811675496894050101534538554708025054935619615099987916342407572616 : Int) * 3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 - (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * 5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805) * (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) = (-880860445974035693883928398998539177593709440826297642741520608118964939573860167789317349310067181770777725980400748426969259012888604397750066063256695124868513 : Int) * 5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 * 3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) = N3.frac (-880860445974035693883928398998539177593709440826297642741520608118964939573860167789317349310067181770777725980400748426969259012888604397750066063256695124868513) (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-880860445974035693883928398998539177593709440826297642741520608118964939573860167789317349310067181770777725980400748426969259012888604397750066063256695124868513 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640) * (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 : Int) = (394067158109972799575151725388336753273771310447930126474933327155425343175446440035041023159496417279874860967429189062670579639734244881695070844419371857047878876335813205551 : Int) * 3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogK : Rat) * L2.lo)) = N3.frac (394067158109972799575151725388336753273771310447930126474933327155425343175446440035041023159496417279874860967429189062670579639734244881695070844419371857047878876335813205551) (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1394410978266262346614563195067244263687391193073139666379701700062116789811675496894050101534538554708025054935619615099987916342407572616 : Int) * 3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 + (7737421068800869113128523905518132838837440536842276522390372394864224950705563772926557746185777373105550937521425691800670553949852197735057916939 : Int) * 5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805) * (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) = (-880860445956162251214998391347212287371962553968583155101414949352243179341723808153187496994606833377088580248526925761294765664829055418125907486488711336739423 : Int) * 5724294314815307440132896986820352619196701812806213373619142253207348102964583075206220114813031475119693329173136785388709526500519160805 * 3130806928811497938404793832867144370734957472716718339115848278753530310607957059369295758195734227497780112292164305614869768885989057286341344508118342565888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) = N3.frac (-880860445956162251214998391347212287371962553968583155101414949352243179341723808153187496994606833377088580248526925761294765664829055418125907486488711336739423) (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (861802496997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-880860445956162251214998391347212287371962553968583155101414949352243179341723808153187496994606833377088580248526925761294765664829055418125907486488711336739423 : Int) * 861802496997 + (1 : Int) * 3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640) * (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) = (-880860445951966299108364070496344017214798972950703641317595582879660003638325867040164260735742052773543093683789608123432709521472626095209491465551522637726303 : Int) * 3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 * 861802496997 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogUp - q11EdgeS003G008082P03LogDown) / q11EdgeS003G008082P03LogDown)) = N3.frac (-880860445951966299108364070496344017214798972950703641317595582879660003638325867040164260735742052773543093683789608123432709521472626095209491465551522637726303) (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-880860445951966299108364070496344017214798972950703641317595582879660003638325867040164260735742052773543093683789608123432709521472626095209491465551522637726303 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640) * (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 : Int) = (394067158112077501073450035907340594732723789012146464148151365428405132461000554402819204578089777208423455012881620395168788787264884324950583440915172562907412043775631909329 : Int) * 3616082002777280118857536876961551748198875880987809681678804761960327508752190403571536600716073032759936029697449772985174583063317361165724252906876685663600640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogUp - q11EdgeS003G008082P03LogDown) / q11EdgeS003G008082P03LogDown)) + ((q11EdgeS003G008082P03LogK : Rat) * L2.hi)) = N3.frac (394067158112077501073450035907340594732723789012146464148151365428405132461000554402819204578089777208423455012881620395168788787264884324950583440915172562907412043775631909329) (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1256410945590 : Int) * 344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 ≤ (394067158109972799575151725388336753273771310447930126474933327155425343175446440035041023159496417279874860967429189062670579639734244881695070844419371857047878876335813205551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243900961890036887355071194783406149702938481494477835474837365815679953502099358060704434461834615208856215816449466539805459403003471605433864013298155528075784040056488984576 rfl
  have hInt115 : (394067158109972799575151725388336753273771310447930126474933327155425343175446440035041023159496417279874860967429189062670579639734244881695070844419371857047878876335813205551 : Int) * 1099511627776 < ((1256410945590 : Int)+1) * 344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100955491316719715776941828303289688099841277053096177441613588808527305557061866645138213158945665167572009671970044586252602488868682741578107737617055735924215959943511015423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogK : Rat) * L2.lo))) = N3.frac (1256410945590) 1099511627776 := root129_rdn_cert (1256410945590 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1256410945598 : Int)-1) * 344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 < (394067158112077501073450035907340594732723789012146464148151365428405132461000554402819204578089777208423455012881620395168788787264884324950583440915172562907412043775631909329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144049559819302158211597137706409679054732952554697366749156638755317510737828161174427908379888344605482342169483517063705731247917430834720169404996770819292009549335629922303 rfl
  have hInt119 : (394067158112077501073450035907340594732723789012146464148151365428405132461000554402819204578089777208423455012881620395168788787264884324950583440915172562907412043775631909329 : Int) * 1099511627776 ≤ (1256410945598 : Int) * 344856453206756603132013023086695837802779758547574012916450954624207259059161224705842647620780280376428225488419511126058061891872154347011971750915211264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200806893387454444920415885380286158748046805992876646167294315868889748321333063531414739240891935770945883318935994062352330643954723512291802345918440444707990450664370077696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogUp - q11EdgeS003G008082P03LogDown) / q11EdgeS003G008082P03LogDown)) + ((q11EdgeS003G008082P03LogK : Rat) * L2.hi))) = N3.frac (1256410945598) 1099511627776 := root129_rup_cert (1256410945598 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082P03LogPositive.lo = N3.frac (628205472795) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G008082P03LogPositive.hi = N3.frac (628205472799) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1256410945590 : Int) * 549755813888 = (628205472795 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogK : Rat) * L2.lo))) = q11EdgeS003G008082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1256410945598 : Int) * 549755813888 = (628205472799 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082P03LogY * q11EdgeS003G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082P03LogY) * q11EdgeS003G008082P03LogP6) / ((1 : Rat) - (q11EdgeS003G008082P03LogY ^ 2))))) + ((q11EdgeS003G008082P03LogUp - q11EdgeS003G008082P03LogDown) / q11EdgeS003G008082P03LogDown)) + ((q11EdgeS003G008082P03LogK : Rat) * L2.hi))) = q11EdgeS003G008082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082P03LogValue : QI := ⟨((628205472795 : Rat) / 549755813888), ((628205472799 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P03LogValue_exact : logI q11EdgeS003G008082P03LogArgument = q11EdgeS003G008082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P03LogArgument q11EdgeS003G008082P03LogK q11EdgeS003G008082P03LogPositive q11EdgeS003G008082P03LogValue q11EdgeS003G008082P03LogK_exact q11EdgeS003G008082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P03LogArgument = N3.frac (79957210883683865690357432996881) (25502909134473539368510501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25502909134473539368510501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25502909134473539368510501562499 rfl
  have hInt7 : (0 : Int) * 25502909134473539368510501562500 < (79957210883683865690357432996881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79957210883683865690357432996880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P03LogPositive.lo = N3.frac (628205472795) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G008082P03LogPositive.hi = N3.frac (628205472799) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G008082P03LogValue.lo = N3.frac (628205472795) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G008082P03LogValue.hi = N3.frac (628205472799) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (628205472795 : Int) * 549755813888 = (628205472795 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G008082P03LogPositive.lo = q11EdgeS003G008082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628205472799 : Int) * 549755813888 = (628205472799 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G008082P03LogPositive.hi = q11EdgeS003G008082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P03AtanMagnitude : Rat := ((8868208598042391 : Rat) / 1145463725000000)
def q11EdgeS003G008082P03AtanReduced : Rat := ((1145463725000000 : Rat) / 8868208598042391)
def q11EdgeS003G008082P03AtanRatio : Rat := ((-252138452826023 : Rat) / 2154017536304092)
def q11EdgeS003G008082P03AtanDown : Rat := ((-128703297917 : Rat) / 1099511627776)
def q11EdgeS003G008082P03AtanUp : Rat := ((-32175824479 : Rat) / 274877906944)
def q11EdgeS003G008082P03AtanIndex : Nat := 1
theorem q11EdgeS003G008082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P03AtanArgument = q11EdgeS003G008082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P03AtanArgument = N3.frac (8868208598042391) (1145463725000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1145463725000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145463724999999 rfl
  have hInt5 : (0 : Int) * 1145463725000000 ≤ (8868208598042391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8868208598042391 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P03AtanMagnitude = N3.frac (8868208598042391) (1145463725000000) := rfl
  have hInt8 : (1145463725000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1145463725000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8868208598042391 : Int) * 1145463725000000 = (8868208598042391 : Int) * 1145463725000000 := rfl
  have hBridge11 : q11EdgeS003G008082P03AtanArgument = q11EdgeS003G008082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P03AtanMagnitude = q11EdgeS003G008082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P03AtanMagnitude = N3.frac (8868208598042391) (1145463725000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1145463725000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145463724999999 rfl
  have hInt5 : (1 : Int) * 1145463725000000 < (8868208598042391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7722744873042390 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1145463725000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1145463725000000 * (8868208598042391 : Int) = (1145463725000000 : Int) * 1 * (8868208598042391 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P03AtanMagnitude) = N3.frac (1145463725000000) (8868208598042391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P03AtanReduced = N3.frac (1145463725000000) (8868208598042391) := rfl
  have hInt14 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1145463725000000 : Int) * 8868208598042391 = (1145463725000000 : Int) * 8868208598042391 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P03AtanMagnitude) = q11EdgeS003G008082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P03AtanIndex_exact : atIdx q11EdgeS003G008082P03AtanReduced = q11EdgeS003G008082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P03AtanReduced = N3.frac (1145463725000000) (8868208598042391) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8868208598042391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8868208598042390 rfl
  have hInt12 : (1 : Int) * 8868208598042391 ≤ (1145463725000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295501201957609 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8868208598042391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8868208598042390 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1145463725000000 : Int) * 8 < (3 : Int) * 8868208598042391 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440915994127172 rfl
  have hBridge25 : q11EdgeS003G008082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G008082P03AtanIndex]
theorem q11EdgeS003G008082P03AtanRatio_exact : (q11EdgeS003G008082P03AtanReduced - (q11EdgeS003G008082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P03AtanReduced * ((q11EdgeS003G008082P03AtanIndex : Rat) / 4)) = q11EdgeS003G008082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P03AtanReduced = N3.frac (1145463725000000) (8868208598042391) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G008082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G008082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35472834392169564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1145463725000000 : Int) * 4 - (1 : Int) * 8868208598042391) * (35472834392169564 : Int) = (-4286353698042391 : Int) * 8868208598042391 * 4 := rfl
  have hBridge16 : (q11EdgeS003G008082P03AtanReduced - ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4286353698042391) (35472834392169564) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1145463725000000 : Int) * (1 : Int) * (8868208598042391 : Int) = (286365931250000 : Int) * 8868208598042391 * 4 := rfl
  have hBridge22 : (q11EdgeS003G008082P03AtanReduced * ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (286365931250000) (8868208598042391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8868208598042391 + (286365931250000 : Int) * 1) * (8868208598042391 : Int) = (9154574529292391 : Int) * 1 * 8868208598042391 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P03AtanReduced * ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9154574529292391) (8868208598042391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35472834392169564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8868208598042391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2154017536304092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9154574529292391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4286353698042391 : Int) * 8868208598042391 * (2154017536304092 : Int) = (-252138452826023 : Int) * 35472834392169564 * (9154574529292391 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P03AtanReduced - ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P03AtanReduced * ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-252138452826023) (2154017536304092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P03AtanRatio = N3.frac (-252138452826023) (2154017536304092) := rfl
  have hInt35 : (2154017536304092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2154017536304092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-252138452826023 : Int) * 2154017536304092 = (-252138452826023 : Int) * 2154017536304092 := rfl
  have hBridge38 : ((q11EdgeS003G008082P03AtanReduced - ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P03AtanReduced * ((q11EdgeS003G008082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P03AtanDown_exact : rdn q11EdgeS003G008082P03AtanRatio = q11EdgeS003G008082P03AtanDown := by
  have hBridge1 : q11EdgeS003G008082P03AtanRatio = N3.frac (-252138452826023) (2154017536304092) := rfl
  have hInt2 : 0 < (2154017536304092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-128703297917 : Int) * 2154017536304092 ≤ (-252138452826023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1725179719761516 rfl
  have hInt4 : (-252138452826023 : Int) * 1099511627776 < ((-128703297917 : Int)+1) * 2154017536304092 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428837816542575 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P03AtanRatio) = N3.frac (-128703297917) 1099511627776 := root129_rdn_cert (-128703297917 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128703297917 : Int) * 1099511627776 = (-128703297917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P03AtanRatio) = q11EdgeS003G008082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P03AtanUp_exact : rup q11EdgeS003G008082P03AtanRatio = q11EdgeS003G008082P03AtanUp := by
  have hBridge1 : q11EdgeS003G008082P03AtanRatio = N3.frac (-252138452826023) (2154017536304092) := rfl
  have hInt2 : 0 < (2154017536304092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-128703297916 : Int)-1) * 2154017536304092 < (-252138452826023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1725179719761515 rfl
  have hInt4 : (-252138452826023 : Int) * 1099511627776 ≤ (-128703297916 : Int) * 2154017536304092 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428837816542576 rfl
  have hBridge5 : (rup q11EdgeS003G008082P03AtanRatio) = N3.frac (-128703297916) 1099511627776 := root129_rup_cert (-128703297916 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P03AtanUp = N3.frac (-32175824479) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128703297916 : Int) * 274877906944 = (-32175824479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P03AtanRatio) = q11EdgeS003G008082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P03AtanH0 : Rat := ((8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G008082P03AtanH1 : Rat := ((2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G008082P03AtanH2 : Rat := ((1212567787636614992896379921144266950997734624840853448103474280848800290813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G008082P03AtanH3 : Rat := ((143164000280026668301422490407887061044272270235119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G008082P03AtanH4 : Rat := ((13149103165708512412917935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G008082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P03AtanP1 : Rat := ((16564538894712056538889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082P03AtanP2 : Rat := ((274383948794428519702814752612106581969354321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082P03AtanP3 : Rat := ((4545043591889992510025377666826525587920874150987735385277356689369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082P03AtanP4 : Rat := ((75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082P03AtanP5 : Rat := ((1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082P03AtanP6 : Rat := ((20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082P03AtanH6_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 6 0 = q11EdgeS003G008082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P03AtanH5_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 5 1 = q11EdgeS003G008082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16564538894712056538889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH6)) = q11EdgeS003G008082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P03AtanDown ^ 2) 5 0 q11EdgeS003G008082P03AtanH6 q11EdgeS003G008082P03AtanH5 q11EdgeS003G008082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cdc4c7762d826bdf : q11EdgeS003G008082P03AtanH4 = N3.frac (13149103165708512412917935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanH4_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 4 2 = q11EdgeS003G008082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH4 = N3.frac (13149103165708512412917935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdc4c7762d826bdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16564538894712056538889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16564538894712056538889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH5) = N3.frac (-16564538894712056538889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16564538894712056538889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13149103165708512412917935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH5)) = N3.frac (13149103165708512412917935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13149103165708512412917935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13149103165708512412917935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH5)) = q11EdgeS003G008082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P03AtanDown ^ 2) 4 1 q11EdgeS003G008082P03AtanH5 q11EdgeS003G008082P03AtanH4 q11EdgeS003G008082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f59fc50a578c541 : q11EdgeS003G008082P03AtanH3 = N3.frac (143164000280026668301422490407887061044272270235119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanH3_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 3 3 = q11EdgeS003G008082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH3 = N3.frac (143164000280026668301422490407887061044272270235119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f59fc50a578c541
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P03AtanH4 = N3.frac (13149103165708512412917935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdc4c7762d826bdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16564538894712056538889 : Int) * (13149103165708512412917935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-217808830818960085820329718717851128809293074215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH4) = N3.frac (-217808830818960085820329718717851128809293074215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-217808830818960085820329718717851128809293074215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143164000280026668301422490407887061044272270235119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH4)) = N3.frac (143164000280026668301422490407887061044272270235119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143164000280026668301422490407887061044272270235119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143164000280026668301422490407887061044272270235119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH4)) = q11EdgeS003G008082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P03AtanDown ^ 2) 3 2 q11EdgeS003G008082P03AtanH4 q11EdgeS003G008082P03AtanH3 q11EdgeS003G008082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a5d2a00319942d1 : q11EdgeS003G008082P03AtanH2 = N3.frac (1212567787636614992896379921144266950997734624840853448103474280848800290813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanH2_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 2 4 = q11EdgeS003G008082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH2 = N3.frac (1212567787636614992896379921144266950997734624840853448103474280848800290813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a5d2a00319942d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P03AtanH3 = N3.frac (143164000280026668301422490407887061044272270235119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f59fc50a578c541
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16564538894712056538889 : Int) * (143164000280026668301422490407887061044272270235119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2371445650961069500969049374115116094142343138790097974959763329397042791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH3) = N3.frac (-2371445650961069500969049374115116094142343138790097974959763329397042791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2371445650961069500969049374115116094142343138790097974959763329397042791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212567787636614992896379921144266950997734624840853448103474280848800290813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH3)) = N3.frac (1212567787636614992896379921144266950997734624840853448103474280848800290813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212567787636614992896379921144266950997734624840853448103474280848800290813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212567787636614992896379921144266950997734624840853448103474280848800290813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH3)) = q11EdgeS003G008082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P03AtanDown ^ 2) 2 3 q11EdgeS003G008082P03AtanH3 q11EdgeS003G008082P03AtanH2 q11EdgeS003G008082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7aa819e44ed8ef3f : q11EdgeS003G008082P03AtanH1 = N3.frac (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanH1_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 1 5 = q11EdgeS003G008082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH1 = N3.frac (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aa819e44ed8ef3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P03AtanH2 = N3.frac (1212567787636614992896379921144266950997734624840853448103474280848800290813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a5d2a00319942d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16564538894712056538889 : Int) * (1212567787636614992896379921144266950997734624840853448103474280848800290813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20085626280781658210368438952684504502988348772639331383507903250354073027967674453026281443926757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH2) = N3.frac (-20085626280781658210368438952684504502988348772639331383507903250354073027967674453026281443926757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20085626280781658210368438952684504502988348772639331383507903250354073027967674453026281443926757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH2)) = N3.frac (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH2)) = q11EdgeS003G008082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P03AtanDown ^ 2) 1 4 q11EdgeS003G008082P03AtanH2 q11EdgeS003G008082P03AtanH1 q11EdgeS003G008082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_662f87c713aafdb1 : q11EdgeS003G008082P03AtanH0 = N3.frac (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanH0_exact : hsum (-q11EdgeS003G008082P03AtanDown ^ 2) 0 6 = q11EdgeS003G008082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge8 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (-16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P03AtanH0 = N3.frac (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_662f87c713aafdb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P03AtanH1 = N3.frac (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7aa819e44ed8ef3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16564538894712056538889 : Int) * (2446979400207869486955881631673148187863135374549294617905325153784309710248672160823494928967818523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-40533085449302433484001223663932482660575276477277274950194858703518751038441807652529508770243223777720601324752044040947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH1) = N3.frac (-40533085449302433484001223663932482660575276477277274950194858703518751038441807652529508770243223777720601324752044040947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-40533085449302433484001223663932482660575276477277274950194858703518751038441807652529508770243223777720601324752044040947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH1)) = N3.frac (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P03AtanDown ^ 2)) * q11EdgeS003G008082P03AtanH1)) = q11EdgeS003G008082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P03AtanDown ^ 2) 0 5 q11EdgeS003G008082P03AtanH1 q11EdgeS003G008082P03AtanH0 q11EdgeS003G008082P03AtanH1_exact hBridge33
theorem q11EdgeS003G008082P03AtanP0_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_093276eb1df80db5 : q11EdgeS003G008082P03AtanP1 = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanP1_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP1 = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_093276eb1df80db5
  have hBridge2 : q11EdgeS003G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge10 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16564538894712056538889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03AtanP0 * (q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16564538894712056538889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16564538894712056538889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P03AtanP0 * (q11EdgeS003G008082P03AtanDown ^ 2)) = q11EdgeS003G008082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03AtanDown ^ 2) 0 q11EdgeS003G008082P03AtanP0 q11EdgeS003G008082P03AtanP1 q11EdgeS003G008082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2ef80e32b1564ff : q11EdgeS003G008082P03AtanP2 = N3.frac (274383948794428519702814752612106581969354321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanP2_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP2 = N3.frac (274383948794428519702814752612106581969354321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2ef80e32b1564ff
  have hBridge2 : q11EdgeS003G008082P03AtanP1 = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_093276eb1df80db5
  have hBridge3 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge10 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16564538894712056538889 : Int) * (16564538894712056538889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (274383948794428519702814752612106581969354321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03AtanP1 * (q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (274383948794428519702814752612106581969354321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274383948794428519702814752612106581969354321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (274383948794428519702814752612106581969354321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P03AtanP1 * (q11EdgeS003G008082P03AtanDown ^ 2)) = q11EdgeS003G008082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03AtanDown ^ 2) 1 q11EdgeS003G008082P03AtanP1 q11EdgeS003G008082P03AtanP2 q11EdgeS003G008082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce48ea9c7ed1cdb6 : q11EdgeS003G008082P03AtanP3 = N3.frac (4545043591889992510025377666826525587920874150987735385277356689369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanP3_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP3 = N3.frac (4545043591889992510025377666826525587920874150987735385277356689369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce48ea9c7ed1cdb6
  have hBridge2 : q11EdgeS003G008082P03AtanP2 = N3.frac (274383948794428519702814752612106581969354321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2ef80e32b1564ff
  have hBridge3 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge10 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274383948794428519702814752612106581969354321 : Int) * (16564538894712056538889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4545043591889992510025377666826525587920874150987735385277356689369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03AtanP2 * (q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (4545043591889992510025377666826525587920874150987735385277356689369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4545043591889992510025377666826525587920874150987735385277356689369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4545043591889992510025377666826525587920874150987735385277356689369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P03AtanP2 * (q11EdgeS003G008082P03AtanDown ^ 2)) = q11EdgeS003G008082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03AtanDown ^ 2) 2 q11EdgeS003G008082P03AtanP2 q11EdgeS003G008082P03AtanP3 q11EdgeS003G008082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b67b16d9faece58 : q11EdgeS003G008082P03AtanP4 = N3.frac (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanP4_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP4 = N3.frac (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b67b16d9faece58
  have hBridge2 : q11EdgeS003G008082P03AtanP3 = N3.frac (4545043591889992510025377666826525587920874150987735385277356689369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce48ea9c7ed1cdb6
  have hBridge3 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge10 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4545043591889992510025377666826525587920874150987735385277356689369 : Int) * (16564538894712056538889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03AtanP3 * (q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P03AtanP3 * (q11EdgeS003G008082P03AtanDown ^ 2)) = q11EdgeS003G008082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03AtanDown ^ 2) 3 q11EdgeS003G008082P03AtanP3 q11EdgeS003G008082P03AtanP4 q11EdgeS003G008082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e41435f8572d092c : q11EdgeS003G008082P03AtanP5 = N3.frac (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanP5_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP5 = N3.frac (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e41435f8572d092c
  have hBridge2 : q11EdgeS003G008082P03AtanP4 = N3.frac (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b67b16d9faece58
  have hBridge3 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge10 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75286551356023571910824869985911760706997110471027704819954523117692664349420801641371041 : Int) * (16564538894712056538889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03AtanP4 * (q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P03AtanP4 * (q11EdgeS003G008082P03AtanDown ^ 2)) = q11EdgeS003G008082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03AtanDown ^ 2) 4 q11EdgeS003G008082P03AtanP4 q11EdgeS003G008082P03AtanP5 q11EdgeS003G008082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f3eab6ff48fdae90 : q11EdgeS003G008082P03AtanP6 = N3.frac (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanP6_exact : (q11EdgeS003G008082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P03AtanP6 = N3.frac (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3eab6ff48fdae90
  have hBridge2 : q11EdgeS003G008082P03AtanP5 = N3.frac (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e41435f8572d092c
  have hBridge3 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-128703297917 : Int) * (-128703297917 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16564538894712056538889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P03AtanDown ^ 2) = (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanDown) := pow_two q11EdgeS003G008082P03AtanDown
  have hBridge10 : (q11EdgeS003G008082P03AtanDown ^ 2) = N3.frac (16564538894712056538889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1247087008185589179281123552720849549358266320862937426768211933499168638788032851337423025058343127687094913449 : Int) * (16564538894712056538889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P03AtanP5 * (q11EdgeS003G008082P03AtanDown ^ 2)) = N3.frac (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P03AtanP5 * (q11EdgeS003G008082P03AtanDown ^ 2)) = q11EdgeS003G008082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P03AtanDown ^ 2) 5 q11EdgeS003G008082P03AtanP5 q11EdgeS003G008082P03AtanP6 q11EdgeS003G008082P03AtanP5_exact hBridge19
def q11EdgeS003G008082P03AtanSeries : QI := ⟨((-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933 : Rat) / (45045 * 2 ^ 520)), ((-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G008082P03AtanShifted : QI := ⟨((1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G008082P03AtanPositive : QI := ⟨((21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G008082P03AtanValue : QI := ⟨((792936098061 : Rat) / 549755813888), ((396468049031 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f7faa0df819163d1 : q11EdgeS003G008082P03AtanSeries.lo = N3.frac (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a1d7daed8942f44 : q11EdgeS003G008082P03AtanSeries.hi = N3.frac (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanSeries_exact : atser q11EdgeS003G008082P03AtanRatio = q11EdgeS003G008082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P03AtanRatio q11EdgeS003G008082P03AtanDown q11EdgeS003G008082P03AtanUp q11EdgeS003G008082P03AtanH0 q11EdgeS003G008082P03AtanP6 q11EdgeS003G008082P03AtanSeries
    q11EdgeS003G008082P03AtanDown_exact q11EdgeS003G008082P03AtanUp_exact q11EdgeS003G008082P03AtanH0_exact q11EdgeS003G008082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P03AtanDown = N3.frac (-128703297917) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P03AtanUp = N3.frac (-32175824479) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G008082P03AtanH0 = N3.frac (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_662f87c713aafdb1
  have hBridge7 : q11EdgeS003G008082P03AtanP6 = N3.frac (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f3eab6ff48fdae90
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-128703297917 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128703297916 rfl
  have hBridge11 : q11EdgeS003G008082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-128703297917 : Int) * (8906962742121835829673758707326503661891855295675982197008039811709825259249912931739191640345434362147683889560818020506893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1146355479334925881497466635826215811386458891955240058603113933930686225497253304009940066632134355502262227589687287983520865131041881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanH0) = N3.frac (-1146355479334925881497466635826215811386458891955240058603113933930686225497253304009940066632134355502262227589687287983520865131041881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G008082P03AtanDown) = N3.frac (128703297917) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-128703297917) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (128703297917 : Int) * (20657421252180284789249778691830138831148962661248153136285482451144273324084051843422803724146216671673992080489355977267731957618161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) = N3.frac (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) / (13 : Rat)) = N3.frac (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1146355479334925881497466635826215811386458891955240058603113933930686225497253304009940066632134355502262227589687287983520865131041881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanH0) - (((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) / (13 : Rat))) = N3.frac (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1146355479334925881497466635826215811386458891955240058603113933930686225497253304009940066632134355502262227589687287983520865131041881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2658678241616326379024717825900932891944835100796130204165388350671696807178065615552518144700207610762889977835920225489753585812231792912670637 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18016163586511840473995750599255449811514020505950451840622278696491886967081306631665754707525222393425320323123953576936762715692236879813103169769351625884523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanH0) + (((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) / (13 : Rat))) = N3.frac (-18016163586511840473995750599255449811514020505950451840622278696491886967081306631665754707525222393425320323123953576936762715692236879813103169769351625884523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-32175824479 : Int) * 1099511627776 - (-128703297917 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G008082P03AtanUp - q11EdgeS003G008082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18016163586511840473995750599255449811514020505950451840622278696491886967081306631665754707525222393425320323123953576936762715692236879813103169769351625884523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanH0) + (((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P03AtanUp - q11EdgeS003G008082P03AtanDown)) = N3.frac (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G008082P03AtanSeries.lo = N3.frac (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7faa0df819163d1
  have hBridge53 : q11EdgeS003G008082P03AtanSeries.hi = N3.frac (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a1d7daed8942f44
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanH0) - (((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) / (13 : Rat))) = q11EdgeS003G008082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G008082P03AtanDown * q11EdgeS003G008082P03AtanH0) + (((-q11EdgeS003G008082P03AtanDown) * q11EdgeS003G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P03AtanUp - q11EdgeS003G008082P03AtanDown)) = q11EdgeS003G008082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_06e4e05d252e0108 : q11EdgeS003G008082P03AtanShifted.lo = N3.frac (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f123c5407b4dc206 : q11EdgeS003G008082P03AtanShifted.hi = N3.frac (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanShifted_exact : atanS q11EdgeS003G008082P03AtanReduced = q11EdgeS003G008082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P03AtanReduced q11EdgeS003G008082P03AtanRatio q11EdgeS003G008082P03AtanIndex q11EdgeS003G008082P03AtanSeries q11EdgeS003G008082P03AtanShifted
    q11EdgeS003G008082P03AtanIndex_exact q11EdgeS003G008082P03AtanRatio_exact q11EdgeS003G008082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082P03AtanSeries.lo = N3.frac (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7faa0df819163d1
  have hBridge9 : q11EdgeS003G008082P03AtanSeries.hi = N3.frac (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a1d7daed8942f44
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18016163586530265114210151741062091106047513970891629547870795878806753108351461490539498702241001344168092761866540404483165642854880872162781936094236433398933 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G008082P03AtanSeries.lo) = N3.frac (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18016163586371221310546766729192865764297987329708006237285935071001436241834981761690618365166903205012825327283059172824398954363911425748629628957729784906603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G008082P03AtanSeries.hi) = N3.frac (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082P03AtanShifted.lo = N3.frac (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06e4e05d252e0108
  have hBridge21 : q11EdgeS003G008082P03AtanShifted.hi = N3.frac (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f123c5407b4dc206
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G008082P03AtanSeries.lo) = q11EdgeS003G008082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G008082P03AtanSeries.hi) = q11EdgeS003G008082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51262dba76d32bb0 : q11EdgeS003G008082P03AtanPositive.lo = N3.frac (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_699343efe12f1a35 : q11EdgeS003G008082P03AtanPositive.hi = N3.frac (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P03AtanPositive_exact : atanP q11EdgeS003G008082P03AtanMagnitude = q11EdgeS003G008082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P03AtanMagnitude q11EdgeS003G008082P03AtanReduced q11EdgeS003G008082P03AtanShifted q11EdgeS003G008082P03AtanPositive
    q11EdgeS003G008082P03AtanReduced_exact q11EdgeS003G008082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P03AtanMagnitude = N3.frac (8868208598042391) (1145463725000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1145463725000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145463724999999 rfl
  have hInt7 : (1 : Int) * 1145463725000000 < (8868208598042391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7722744873042390 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P03AtanShifted.lo = N3.frac (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06e4e05d252e0108
  have hBridge24 : q11EdgeS003G008082P03AtanShifted.hi = N3.frac (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f123c5407b4dc206
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1894052197162925188968853325109789701251168856051645677102018547511301564979841533026374436074175711587215761251336561636335066591763666328600294502946418645249761467791910533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P03AtanShifted.hi) = N3.frac (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1894052197147757589865630495055524807112748144278894377429246853242095321590458852575182235435381236411059895239042130704507616713300045030341087055326609998774217768110315899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P03AtanShifted.lo) = N3.frac (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P03AtanPositive.lo = N3.frac (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51262dba76d32bb0
  have hBridge46 : q11EdgeS003G008082P03AtanPositive.hi = N3.frac (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_699343efe12f1a35
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P03AtanShifted.hi) = q11EdgeS003G008082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P03AtanShifted.lo) = q11EdgeS003G008082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P03AtanValue_exact : atanI q11EdgeS003G008082P03AtanArgument = q11EdgeS003G008082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P03AtanArgument q11EdgeS003G008082P03AtanMagnitude q11EdgeS003G008082P03AtanPositive q11EdgeS003G008082P03AtanValue
    q11EdgeS003G008082P03AtanMagnitude_exact q11EdgeS003G008082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P03AtanArgument = N3.frac (8868208598042391) (1145463725000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1145463725000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145463724999999 rfl
  have hInt7 : (0 : Int) * 1145463725000000 ≤ (8868208598042391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8868208598042391 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P03AtanPositive.lo = N3.frac (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51262dba76d32bb0
  have hBridge10 : q11EdgeS003G008082P03AtanPositive.hi = N3.frac (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_699343efe12f1a35
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1585872196122 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2129021731755475476590487312544899148250189590066827777718940674312975716028349779100377353573693695099348547738752878305973444918417475829601277274676854472957197164899991552 rfl
  have hInt13 : (21267320781297571741004115302755608755678263957880280880785763779161315589204860119582231511625711639899461064746516532773894148867968429078503477475668525498235158264354101627 : Int) * 1099511627776 < ((1585872196122 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12615966261512695576883925676815021232909674506334157566508545293276058969876506753371312777308341580786820520913841461555045687192523277179117075251667337527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P03AtanPositive.lo) = N3.frac (1585872196122) 1099511627776 := root129_rdn_cert (1585872196122 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1585872196124 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4060985398987064893805594913892539461746654732008826822607756022455545316115973419364056085350894082901888725646637408468323420786046836520897278212852467613317128443444330495 rfl
  have hInt17 : (21267320781312739340181063072776214505084056734599831782364334793912526759315380229871368885694030397737975381413221140085152444089695022076067780583843037909754293726667417221 : Int) * 1099511627776 ≤ (1585872196124 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10684002594281106159668818075467380919413209364392158521619729945133489369788883113107634045531141192984280343005956931392695711324893916487821074313491724386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G008082P03AtanPositive.hi) = N3.frac (1585872196124) 1099511627776 := root129_rup_cert (1585872196124 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P03AtanValue.lo = N3.frac (792936098061) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G008082P03AtanValue.hi = N3.frac (396468049031) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1585872196122 : Int) * 549755813888 = (792936098061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P03AtanPositive.lo) = q11EdgeS003G008082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1585872196124 : Int) * 274877906944 = (396468049031 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P03AtanPositive.hi) = q11EdgeS003G008082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P03 : EV := ⟨⟨((-116983330081 : Rat) / 274877906944), ((-467933320315 : Rat) / 1099511627776)⟩, ⟨((628205472795 : Rat) / 1099511627776), ((628205472799 : Rat) / 1099511627776)⟩, ⟨((792936098061 : Rat) / 549755813888), ((396468049031 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G008082P03AtU_exact : edge q11EdgeS003G008082P03U q11EdgeS003G008082Y = q11EdgeS003G008082P03 := by
  refine q11Edge082_exact q11EdgeS003G008082P03U q11EdgeS003G008082Y q11EdgeS003G008082P03LogArgument q11EdgeS003G008082P03AtanArgument q11EdgeS003G008082P03LogValue q11EdgeS003G008082P03AtanValue q11EdgeS003G008082P03
    q11EdgeS003G008082P03LogArgument_exact q11EdgeS003G008082P03AtanArgument_exact q11EdgeS003G008082P03LogValue_exact q11EdgeS003G008082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P03U = N3.frac (8868208598042391) (5050040508201250) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (5050040508201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5050040508201249 rfl
  have hInt18 : (0 : Int) * 5050040508201250 ≤ (8868208598042391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8868208598042391 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P03LogValue.lo = N3.frac (628205472795) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G008082P03LogValue.hi = N3.frac (628205472799) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (628205472795 : Int) * (1099511627776 : Int) = (628205472795 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) = N3.frac (628205472795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (628205472799 : Int) * (1099511627776 : Int) = (628205472799 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) = N3.frac (628205472799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P03AtanValue.lo = N3.frac (792936098061) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G008082P03AtanValue.hi = N3.frac (396468049031) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((628205472795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-471306154981 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) - (1 : Rat)) = N3.frac (-471306154981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8868208598042391 : Int) * (-471306154981 : Int) * (5552578259507094665297920000 : Int) = (-4179641295912803865853799571 : Int) * 5050040508201250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) - (1 : Rat))) = N3.frac (-4179641295912803865853799571) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (792936098061 : Int) * (69407228243838683316224 : Int) = (22706988414297958430625 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.lo) = N3.frac (22706988414297958430625) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4179641295912803865853799571 : Int) * 69407228243838683316224 + (22706988414297958430625 : Int) * 5552578259507094665297920000) * (5552578259507094665297920000 : Int) = (-2363082222768967191403799571 : Int) * 5552578259507094665297920000 * 69407228243838683316224 := rfl
  have hBridge57 : ((q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.lo)) = N3.frac (-2363082222768967191403799571) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((628205472799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-471306154977 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) - (1 : Rat)) = N3.frac (-471306154977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5050040508201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8868208598042391 : Int) * (-471306154977 : Int) * (5552578259507094665297920000 : Int) = (-4179641295877331031461630007 : Int) * 5050040508201250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) - (1 : Rat))) = N3.frac (-4179641295877331031461630007) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34703614121919341658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (396468049031 : Int) * (34703614121919341658112 : Int) = (11353494207163297511875 : Int) * 4040032406561 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.hi) = N3.frac (11353494207163297511875) (34703614121919341658112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34703614121919341658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5552578259507094665297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4179641295877331031461630007 : Int) * 34703614121919341658112 + (11353494207163297511875 : Int) * 5552578259507094665297920000) * (5552578259507094665297920000 : Int) = (-2363082222731203429561630007 : Int) * 5552578259507094665297920000 * 34703614121919341658112 := rfl
  have hBridge77 : ((q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.hi)) = N3.frac (-2363082222731203429561630007) (5552578259507094665297920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5552578259507094665297920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-467933320324 : Int) * 5552578259507094665297920000 ≤ (-2363082222768967191403799571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4776359768712545429465595904 rfl
  have hInt80 : (-2363082222768967191403799571 : Int) * 1099511627776 < ((-467933320324 : Int)+1) * 5552578259507094665297920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776218490794549235832324095 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.lo))) = N3.frac (-467933320324) 1099511627776 := root129_rdn_cert (-467933320324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5552578259507094665297920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-467933320315 : Int)-1) * 5552578259507094665297920000 < (-2363082222731203429561630007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877428946684841820126445567 rfl
  have hInt84 : (-2363082222731203429561630007 : Int) * 1099511627776 ≤ (-467933320315 : Int) * 5552578259507094665297920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3675149312822252845171474432 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.hi))) = N3.frac (-467933320315) 1099511627776 := root129_rup_cert (-467933320315 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P03.g.lo = N3.frac (-116983330081) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-467933320324 : Int) * 274877906944 = (-116983330081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.lo))) = q11EdgeS003G008082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P03.g.hi = N3.frac (-467933320315) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-467933320315 : Int) * 1099511627776 = (-467933320315 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P03AtanValue.hi))) = q11EdgeS003G008082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P03.l.lo = N3.frac (628205472795) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (628205472795 : Int) * 1099511627776 = (628205472795 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.lo) = q11EdgeS003G008082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P03.l.hi = N3.frac (628205472799) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (628205472799 : Int) * 1099511627776 = (628205472799 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P03LogValue.hi) = q11EdgeS003G008082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P03.a.lo = N3.frac (792936098061) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (792936098061 : Int) * 549755813888 = (792936098061 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G008082P03AtanValue.lo = q11EdgeS003G008082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P03.a.hi = N3.frac (396468049031) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (396468049031 : Int) * 274877906944 = (396468049031 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G008082P03AtanValue.hi = q11EdgeS003G008082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P03_exact : edge (q11EdgeS003G008082X - pinnedEdge 3) q11EdgeS003G008082Y = q11EdgeS003G008082P03 := by
  rw [q11EdgeS003G008082P03U_exact]
  exact q11EdgeS003G008082P03AtU_exact

end Li2Lean.P0.Q11Data
end
