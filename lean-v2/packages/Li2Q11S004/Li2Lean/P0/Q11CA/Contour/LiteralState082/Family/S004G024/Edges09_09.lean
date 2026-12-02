/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082F00U : Rat := ((14842614293541122387949 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082F00LogArgument : Rat := ((243586395418446439099163550148853628060426601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082F00AtanArgument : Rat := ((14842614293541122387949 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082F00U_exact : q11EdgeS004G024082X + frequencyEdge 0 = q11EdgeS004G024082F00U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 2 + (1 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (14842614293541122387949 : Int) * 5887976825446319005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G024082X + frequencyEdge 0) = N3.frac (14842614293541122387949) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082F00U = N3.frac (14842614293541122387949) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14842614293541122387949 : Int) * 5887976825446319005000 = (14842614293541122387949 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X + frequencyEdge 0) = q11EdgeS004G024082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082F00LogArgument_exact : q11EdgeS004G024082F00U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082F00LogArgument := by
  have hBridge1 : q11EdgeS004G024082F00U = N3.frac (14842614293541122387949) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14842614293541122387949 : Int) * (14842614293541122387949 : Int) * (34668271096992912541193318904224190025000000 : Int) = (220303199066831231628561050148853628060426601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082F00U * q11EdgeS004G024082F00U) = N3.frac (220303199066831231628561050148853628060426601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00U ^ 2) = (q11EdgeS004G024082F00U * q11EdgeS004G024082F00U) := pow_two q11EdgeS004G024082F00U
  have hBridge8 : (q11EdgeS004G024082F00U ^ 2) = N3.frac (220303199066831231628561050148853628060426601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((220303199066831231628561050148853628060426601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (243586395418446439099163550148853628060426601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082F00U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (243586395418446439099163550148853628060426601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082F00LogArgument = N3.frac (243586395418446439099163550148853628060426601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243586395418446439099163550148853628060426601 : Int) * 34668271096992912541193318904224190025000000 = (243586395418446439099163550148853628060426601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082F00U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082F00AtanArgument_exact : q11EdgeS004G024082F00U / q11EdgeS004G024082Y = q11EdgeS004G024082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G024082F00U = N3.frac (14842614293541122387949) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14842614293541122387949 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (14842614293541122387949 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082F00U / q11EdgeS004G024082Y) = N3.frac (14842614293541122387949) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082F00AtanArgument = N3.frac (14842614293541122387949) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14842614293541122387949 : Int) * 4825266453950000000000 = (14842614293541122387949 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082F00U / q11EdgeS004G024082Y) = q11EdgeS004G024082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082F00LogK : Int := 3
def q11EdgeS004G024082F00LogDown : Rat := ((482837162151 : Rat) / 549755813888)
def q11EdgeS004G024082F00LogUp : Rat := ((965674324303 : Rat) / 1099511627776)
def q11EdgeS004G024082F00LogY : Rat := ((-66918651737 : Rat) / 1032592976039)
theorem q11EdgeS004G024082F00LogK_exact : logRed q11EdgeS004G024082F00LogArgument = q11EdgeS004G024082F00LogK := by
  have hBridge1 : q11EdgeS004G024082F00LogArgument = N3.frac (243586395418446439099163550148853628060426601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11788560023948656283564513308664020906133401 : Int) * 243586395418446439099163550148853628060426601 + (-82828844720114162067947606158546231585895979 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082F00LogArgument.num = (243586395418446439099163550148853628060426601 : Int) ∧ q11EdgeS004G024082F00LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (11788560023948656283564513308664020906133401) (-82828844720114162067947606158546231585895979) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 243586395418446439099163550148853628060426601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (243586395418446439099163550148853628060426601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 243586395418446439099163550148853628060426601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277346168775943300329546551233793520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243586395418446439099163550148853628060426601 : Int) * 1 * (277346168775943300329546551233793520200000000 : Int) = (243586395418446439099163550148853628060426601 : Int) * 34668271096992912541193318904224190025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082F00LogArgument / pow2z (3 : Int)) = N3.frac (243586395418446439099163550148853628060426601) (277346168775943300329546551233793520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (277346168775943300329546551233793520200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277346168775943300329546551233793520199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (243586395418446439099163550148853628060426601 : Int) * 3 ≤ (4 : Int) * 277346168775943300329546551233793520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378625488848433884020695554488613196618720197 rfl
  have hBridge42 : (q11EdgeS004G024082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (277346168775943300329546551233793520200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277346168775943300329546551233793520199999999 rfl
  have hInt45 : (2 : Int) * 277346168775943300329546551233793520200000000 ≤ (243586395418446439099163550148853628060426601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176066848703452716638397547978973843781279803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G024082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 243586395418446439099163550148853628060426601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G024082F00LogDown_exact : rdn (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK) = q11EdgeS004G024082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogArgument = N3.frac (243586395418446439099163550148853628060426601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (277346168775943300329546551233793520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243586395418446439099163550148853628060426601 : Int) * 1 * (277346168775943300329546551233793520200000000 : Int) = (243586395418446439099163550148853628060426601 : Int) * 34668271096992912541193318904224190025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK) = N3.frac (243586395418446439099163550148853628060426601) (277346168775943300329546551233793520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (277346168775943300329546551233793520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (965674324302 : Int) * 277346168775943300329546551233793520200000000 ≤ (243586395418446439099163550148853628060426601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166935932593446315465077641761933854080869376 rfl
  have hInt18 : (243586395418446439099163550148853628060426601 : Int) * 1099511627776 < ((965674324302 : Int)+1) * 277346168775943300329546551233793520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110410236182496984864468909471859666119130623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK)) = N3.frac (965674324302) 1099511627776 := root129_rdn_cert (965674324302 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F00LogDown = N3.frac (482837162151) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965674324302 : Int) * 549755813888 = (482837162151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK)) = q11EdgeS004G024082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F00LogUp_exact : rup (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK) = q11EdgeS004G024082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogArgument = N3.frac (243586395418446439099163550148853628060426601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (277346168775943300329546551233793520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243586395418446439099163550148853628060426601 : Int) * 1 * (277346168775943300329546551233793520200000000 : Int) = (243586395418446439099163550148853628060426601 : Int) * 34668271096992912541193318904224190025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK) = N3.frac (243586395418446439099163550148853628060426601) (277346168775943300329546551233793520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (277346168775943300329546551233793520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((965674324303 : Int)-1) * 277346168775943300329546551233793520200000000 < (243586395418446439099163550148853628060426601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166935932593446315465077641761933854080869375 rfl
  have hInt18 : (243586395418446439099163550148853628060426601 : Int) * 1099511627776 ≤ (965674324303 : Int) * 277346168775943300329546551233793520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110410236182496984864468909471859666119130624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK)) = N3.frac (965674324303) 1099511627776 := root129_rup_cert (965674324303 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F00LogUp = N3.frac (965674324303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965674324303 : Int) * 1099511627776 = (965674324303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082F00LogArgument / pow2z q11EdgeS004G024082F00LogK)) = q11EdgeS004G024082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F00LogY_exact : logCoordinate q11EdgeS004G024082F00LogDown = q11EdgeS004G024082F00LogY := by
  have hBridge1 : q11EdgeS004G024082F00LogDown = N3.frac (482837162151) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((482837162151 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-66918651737 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082F00LogDown - (1 : Rat)) = N3.frac (-66918651737) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((482837162151 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1032592976039 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082F00LogDown + (1 : Rat)) = N3.frac (1032592976039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-66918651737 : Int) * 549755813888 * (1032592976039 : Int) = (-66918651737 : Int) * 549755813888 * (1032592976039 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082F00LogDown - (1 : Rat)) / (q11EdgeS004G024082F00LogDown + (1 : Rat))) = N3.frac (-66918651737) (1032592976039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082F00LogDown = ((q11EdgeS004G024082F00LogDown - (1 : Rat)) / (q11EdgeS004G024082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082F00LogDown = N3.frac (-66918651737) (1032592976039) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt23 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-66918651737 : Int) * 1032592976039 = (-66918651737 : Int) * 1032592976039 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082F00LogDown = q11EdgeS004G024082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082F00LogH0 : Rat := ((683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484 : Rat) / 682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495)
def q11EdgeS004G024082F00LogH1 : Rat := ((213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781 : Rat) / 639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095)
def q11EdgeS004G024082F00LogH2 : Rat := ((120369191888313274462252250096100875446396025984184344468975488301915330464 : Rat) / 600039994177054608624310626815077679340764838874570703561403776910463441695)
def q11EdgeS004G024082F00LogH3 : Rat := ((112920569471933903643722769780449778427131844597775 : Rat) / 787861540280484428606823399530533766109229320782613)
def q11EdgeS004G024082F00LogH4 : Rat := ((11769033749368548147479252 : Rat) / 105558577162342803984822579)
def q11EdgeS004G024082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F00LogP1 : Rat := ((4478105950297893117169 : Rat) / 1066248254165078828129521)
def q11EdgeS004G024082F00LogP2 : Rat := ((20053432902093396381005832420356663562574561 : Rat) / 1136885339510078540558186723709283933779551689441)
def q11EdgeS004G024082F00LogP3 : Rat := ((89801397202763985426634672979810207224983025372153886663271737809 : Rat) / 1212202008438494158836991165282985210789423916918324653659401569516087761)
def q11EdgeS004G024082F00LogP4 : Rat := ((402140171158761977723588898308542209936262075000297322903645953139003617790022684342721 : Rat) / 1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481)
def q11EdgeS004G024082F00LogP5 : Rat := ((1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849 : Rat) / 1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601)
def q11EdgeS004G024082F00LogP6 : Rat := ((8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481 : Rat) / 1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121)
theorem q11EdgeS004G024082F00LogH6_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 6 0 = q11EdgeS004G024082F00LogH6 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082F00LogH5_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 5 1 = q11EdgeS004G024082F00LogH5 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4478105950297893117169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1066248254165078828129521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH6)) = q11EdgeS004G024082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 5 0 q11EdgeS004G024082F00LogH6 q11EdgeS004G024082F00LogH5 q11EdgeS004G024082F00LogH6_exact hBridge32
theorem q11EdgeS004G024082F00LogH4_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 4 2 = q11EdgeS004G024082F00LogH4 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH4 = N3.frac (11769033749368548147479252) (105558577162342803984822579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11728730795815867109424731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4478105950297893117169 : Int) * (1 : Int) * (11728730795815867109424731 : Int) = (4478105950297893117169 : Int) * 1066248254165078828129521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH5) = N3.frac (4478105950297893117169) (11728730795815867109424731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11728730795815867109424731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105558577162342803984822579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11728730795815867109424731 + (4478105950297893117169 : Int) * 9) * (105558577162342803984822579 : Int) = (11769033749368548147479252 : Int) * 9 * 11728730795815867109424731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH5)) = N3.frac (11769033749368548147479252) (105558577162342803984822579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105558577162342803984822579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105558577162342803984822579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11769033749368548147479252 : Int) * 105558577162342803984822579 = (11769033749368548147479252 : Int) * 105558577162342803984822579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH5)) = q11EdgeS004G024082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 4 1 q11EdgeS004G024082F00LogH5 q11EdgeS004G024082F00LogH4 q11EdgeS004G024082F00LogH5_exact hBridge32
theorem q11EdgeS004G024082F00LogH3_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 3 3 = q11EdgeS004G024082F00LogH3 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH3 = N3.frac (112920569471933903643722769780449778427131844597775) (787861540280484428606823399530533766109229320782613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F00LogH4 = N3.frac (11769033749368548147479252) (105558577162342803984822579) := rfl
  have hInt19 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105558577162342803984822579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112551648611497775515260485647219109444175617254659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4478105950297893117169 : Int) * (11769033749368548147479252 : Int) * (112551648611497775515260485647219109444175617254659 : Int) = (52702980062304018351754876175809854708032477588 : Int) * 1066248254165078828129521 * 105558577162342803984822579 := rfl
  have hBridge23 : ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH4) = N3.frac (52702980062304018351754876175809854708032477588) (112551648611497775515260485647219109444175617254659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112551648611497775515260485647219109444175617254659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (787861540280484428606823399530533766109229320782613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112551648611497775515260485647219109444175617254659 + (52702980062304018351754876175809854708032477588 : Int) * 7) * (787861540280484428606823399530533766109229320782613 : Int) = (112920569471933903643722769780449778427131844597775 : Int) * 7 * 112551648611497775515260485647219109444175617254659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH4)) = N3.frac (112920569471933903643722769780449778427131844597775) (787861540280484428606823399530533766109229320782613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (787861540280484428606823399530533766109229320782613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (787861540280484428606823399530533766109229320782613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112920569471933903643722769780449778427131844597775 : Int) * 787861540280484428606823399530533766109229320782613 = (112920569471933903643722769780449778427131844597775 : Int) * 787861540280484428606823399530533766109229320782613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH4)) = q11EdgeS004G024082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 3 2 q11EdgeS004G024082F00LogH4 q11EdgeS004G024082F00LogH3 q11EdgeS004G024082F00LogH4_exact hBridge32
theorem q11EdgeS004G024082F00LogH2_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 2 4 = q11EdgeS004G024082F00LogH2 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH2 = N3.frac (120369191888313274462252250096100875446396025984184344468975488301915330464) (600039994177054608624310626815077679340764838874570703561403776910463441695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F00LogH3 = N3.frac (112920569471933903643722769780449778427131844597775) (787861540280484428606823399530533766109229320782613) := rfl
  have hInt19 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (787861540280484428606823399530533766109229320782613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120007998835410921724862125363015535868152967774914140712280755382092688339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4478105950297893117169 : Int) * (112920569471933903643722769780449778427131844597775 : Int) * (120007998835410921724862125363015535868152967774914140712280755382092688339 : Int) = (72238610580470547478024946617067915648611641854040751338946583964528425 : Int) * 1066248254165078828129521 * 787861540280484428606823399530533766109229320782613 := rfl
  have hBridge23 : ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH3) = N3.frac (72238610580470547478024946617067915648611641854040751338946583964528425) (120007998835410921724862125363015535868152967774914140712280755382092688339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120007998835410921724862125363015535868152967774914140712280755382092688339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (600039994177054608624310626815077679340764838874570703561403776910463441695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120007998835410921724862125363015535868152967774914140712280755382092688339 + (72238610580470547478024946617067915648611641854040751338946583964528425 : Int) * 5) * (600039994177054608624310626815077679340764838874570703561403776910463441695 : Int) = (120369191888313274462252250096100875446396025984184344468975488301915330464 : Int) * 5 * 120007998835410921724862125363015535868152967774914140712280755382092688339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH3)) = N3.frac (120369191888313274462252250096100875446396025984184344468975488301915330464) (600039994177054608624310626815077679340764838874570703561403776910463441695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (600039994177054608624310626815077679340764838874570703561403776910463441695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (600039994177054608624310626815077679340764838874570703561403776910463441695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120369191888313274462252250096100875446396025984184344468975488301915330464 : Int) * 600039994177054608624310626815077679340764838874570703561403776910463441695 = (120369191888313274462252250096100875446396025984184344468975488301915330464 : Int) * 600039994177054608624310626815077679340764838874570703561403776910463441695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH3)) = q11EdgeS004G024082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 2 3 q11EdgeS004G024082F00LogH3 q11EdgeS004G024082F00LogH2 q11EdgeS004G024082F00LogH3_exact hBridge32
theorem q11EdgeS004G024082F00LogH1_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 1 5 = q11EdgeS004G024082F00LogH1 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH1 = N3.frac (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781) (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F00LogH2 = N3.frac (120369191888313274462252250096100875446396025984184344468975488301915330464) (600039994177054608624310626815077679340764838874570703561403776910463441695) := rfl
  have hInt19 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (600039994177054608624310626815077679340764838874570703561403776910463441695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4478105950297893117169 : Int) * (120369191888313274462252250096100875446396025984184344468975488301915330464 : Int) * (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) = (539025994427604563616118002187399167142226619615527245410651320036754409969166113185029707136416 : Int) * 1066248254165078828129521 * 600039994177054608624310626815077679340764838874570703561403776910463441695 := rfl
  have hBridge23 : ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH2) = N3.frac (539025994427604563616118002187399167142226619615527245410651320036754409969166113185029707136416) (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 + (539025994427604563616118002187399167142226619615527245410651320036754409969166113185029707136416 : Int) * 3) * (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) = (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781 : Int) * 3 * 639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH2)) = N3.frac (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781) (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781 : Int) * 639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 = (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781 : Int) * 639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH2)) = q11EdgeS004G024082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 1 4 q11EdgeS004G024082F00LogH2 q11EdgeS004G024082F00LogH1 q11EdgeS004G024082F00LogH2_exact hBridge32
theorem q11EdgeS004G024082F00LogH0_exact : hsum (q11EdgeS004G024082F00LogY ^ 2) 0 6 = q11EdgeS004G024082F00LogH0 := by
  have hBridge1 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt2 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge6 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge8 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F00LogH0 = N3.frac (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484) (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F00LogH1 = N3.frac (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781) (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095) := rfl
  have hInt19 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4478105950297893117169 : Int) * (213802891401263785356255227057096844839698931021232622579682828774274218630387131116877386004395781 : Int) * (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) = (957432000174893604502637057408793775363671028667634030189574123111843197331249697121316604040361194033410863138482263989 : Int) * 1066248254165078828129521 * 639791596220508542377917327164728337017670113204851286002816532362712392661253895011077068891778095 := rfl
  have hBridge23 : ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH1) = N3.frac (957432000174893604502637057408793775363671028667634030189574123111843197331249697121316604040361194033410863138482263989) (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 + (957432000174893604502637057408793775363671028667634030189574123111843197331249697121316604040361194033410863138482263989 : Int) * 1) * (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) = (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484 : Int) * 1 * 682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH1)) = N3.frac (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484) (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484 : Int) * 682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 = (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484 : Int) * 682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F00LogY ^ 2) * q11EdgeS004G024082F00LogH1)) = q11EdgeS004G024082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 0 5 q11EdgeS004G024082F00LogH1 q11EdgeS004G024082F00LogH0 q11EdgeS004G024082F00LogH1_exact hBridge32
theorem q11EdgeS004G024082F00LogP0_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F00LogP0 := by
  have hBridge1 : q11EdgeS004G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082F00LogP1_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F00LogP1 := by
  have hBridge1 : q11EdgeS004G024082F00LogP1 = N3.frac (4478105950297893117169) (1066248254165078828129521) := rfl
  have hBridge2 : q11EdgeS004G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt4 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge8 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge10 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4478105950297893117169 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1 * 1066248254165078828129521 := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogP0 * (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4478105950297893117169 : Int) * 1066248254165078828129521 = (4478105950297893117169 : Int) * 1066248254165078828129521 := rfl
  have hBridge19 : (q11EdgeS004G024082F00LogP0 * (q11EdgeS004G024082F00LogY ^ 2)) = q11EdgeS004G024082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 0 q11EdgeS004G024082F00LogP0 q11EdgeS004G024082F00LogP1 q11EdgeS004G024082F00LogP0_exact hBridge19
theorem q11EdgeS004G024082F00LogP2_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F00LogP2 := by
  have hBridge1 : q11EdgeS004G024082F00LogP2 = N3.frac (20053432902093396381005832420356663562574561) (1136885339510078540558186723709283933779551689441) := rfl
  have hBridge2 : q11EdgeS004G024082F00LogP1 = N3.frac (4478105950297893117169) (1066248254165078828129521) := rfl
  have hBridge3 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt4 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge8 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge10 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge9.trans hBridge8
  have hInt11 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1136885339510078540558186723709283933779551689441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4478105950297893117169 : Int) * (4478105950297893117169 : Int) * (1136885339510078540558186723709283933779551689441 : Int) = (20053432902093396381005832420356663562574561 : Int) * 1066248254165078828129521 * 1066248254165078828129521 := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogP1 * (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (20053432902093396381005832420356663562574561) (1136885339510078540558186723709283933779551689441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1136885339510078540558186723709283933779551689441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1136885339510078540558186723709283933779551689441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20053432902093396381005832420356663562574561 : Int) * 1136885339510078540558186723709283933779551689441 = (20053432902093396381005832420356663562574561 : Int) * 1136885339510078540558186723709283933779551689441 := rfl
  have hBridge19 : (q11EdgeS004G024082F00LogP1 * (q11EdgeS004G024082F00LogY ^ 2)) = q11EdgeS004G024082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 1 q11EdgeS004G024082F00LogP1 q11EdgeS004G024082F00LogP2 q11EdgeS004G024082F00LogP1_exact hBridge19
theorem q11EdgeS004G024082F00LogP3_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F00LogP3 := by
  have hBridge1 : q11EdgeS004G024082F00LogP3 = N3.frac (89801397202763985426634672979810207224983025372153886663271737809) (1212202008438494158836991165282985210789423916918324653659401569516087761) := rfl
  have hBridge2 : q11EdgeS004G024082F00LogP2 = N3.frac (20053432902093396381005832420356663562574561) (1136885339510078540558186723709283933779551689441) := rfl
  have hBridge3 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt4 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge8 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge10 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge9.trans hBridge8
  have hInt11 : (1136885339510078540558186723709283933779551689441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1212202008438494158836991165282985210789423916918324653659401569516087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20053432902093396381005832420356663562574561 : Int) * (4478105950297893117169 : Int) * (1212202008438494158836991165282985210789423916918324653659401569516087761 : Int) = (89801397202763985426634672979810207224983025372153886663271737809 : Int) * 1136885339510078540558186723709283933779551689441 * 1066248254165078828129521 := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogP2 * (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (89801397202763985426634672979810207224983025372153886663271737809) (1212202008438494158836991165282985210789423916918324653659401569516087761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1212202008438494158836991165282985210789423916918324653659401569516087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212202008438494158836991165282985210789423916918324653659401569516087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89801397202763985426634672979810207224983025372153886663271737809 : Int) * 1212202008438494158836991165282985210789423916918324653659401569516087761 = (89801397202763985426634672979810207224983025372153886663271737809 : Int) * 1212202008438494158836991165282985210789423916918324653659401569516087761 := rfl
  have hBridge19 : (q11EdgeS004G024082F00LogP2 * (q11EdgeS004G024082F00LogY ^ 2)) = q11EdgeS004G024082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 2 q11EdgeS004G024082F00LogP2 q11EdgeS004G024082F00LogP3 q11EdgeS004G024082F00LogP2_exact hBridge19
theorem q11EdgeS004G024082F00LogP4_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F00LogP4 := by
  have hBridge1 : q11EdgeS004G024082F00LogP4 = N3.frac (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721) (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481) := rfl
  have hBridge2 : q11EdgeS004G024082F00LogP3 = N3.frac (89801397202763985426634672979810207224983025372153886663271737809) (1212202008438494158836991165282985210789423916918324653659401569516087761) := rfl
  have hBridge3 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt4 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge8 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge10 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge9.trans hBridge8
  have hInt11 : (1212202008438494158836991165282985210789423916918324653659401569516087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89801397202763985426634672979810207224983025372153886663271737809 : Int) * (4478105950297893117169 : Int) * (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 : Int) = (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721 : Int) * 1212202008438494158836991165282985210789423916918324653659401569516087761 * 1066248254165078828129521 := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogP3 * (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721) (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721 : Int) * 1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 = (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721 : Int) * 1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 := rfl
  have hBridge19 : (q11EdgeS004G024082F00LogP3 * (q11EdgeS004G024082F00LogY ^ 2)) = q11EdgeS004G024082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 3 q11EdgeS004G024082F00LogP3 q11EdgeS004G024082F00LogP4 q11EdgeS004G024082F00LogP3_exact hBridge19
theorem q11EdgeS004G024082F00LogP5_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F00LogP5 := by
  have hBridge1 : q11EdgeS004G024082F00LogP5 = N3.frac (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849) (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601) := rfl
  have hBridge2 : q11EdgeS004G024082F00LogP4 = N3.frac (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721) (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481) := rfl
  have hBridge3 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt4 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge8 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge10 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge9.trans hBridge8
  have hInt11 : (1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402140171158761977723588898308542209936262075000297322903645953139003617790022684342721 : Int) * (4478105950297893117169 : Int) * (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 : Int) = (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849 : Int) * 1292508275192946550258418842757026943470040632737073305056195014874166449820714939416317310892481 * 1066248254165078828129521 := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogP4 * (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849) (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849 : Int) * 1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 = (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849 : Int) * 1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 := rfl
  have hBridge19 : (q11EdgeS004G024082F00LogP4 * (q11EdgeS004G024082F00LogY ^ 2)) = q11EdgeS004G024082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 4 q11EdgeS004G024082F00LogP4 q11EdgeS004G024082F00LogP5 q11EdgeS004G024082F00LogP4_exact hBridge19
theorem q11EdgeS004G024082F00LogP6_exact : (q11EdgeS004G024082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F00LogP6 := by
  have hBridge1 : q11EdgeS004G024082F00LogP6 = N3.frac (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481) (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121) := rfl
  have hBridge2 : q11EdgeS004G024082F00LogP5 = N3.frac (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849) (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601) := rfl
  have hBridge3 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hInt4 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge8 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge10 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge9.trans hBridge8
  have hInt11 : (1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1800826293319865196203129697200423041720738509276302807793842855566766109112756321448348869636024088605276849 : Int) * (4478105950297893117169 : Int) * (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 : Int) = (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481 : Int) * 1378134691918396523744922394584949034537354489490149100095974932634585625565769316719205456917248533404557231916373031601 * 1066248254165078828129521 := rfl
  have hBridge15 : (q11EdgeS004G024082F00LogP5 * (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481) (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481 : Int) * 1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 = (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481 : Int) * 1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 := rfl
  have hBridge19 : (q11EdgeS004G024082F00LogP5 * (q11EdgeS004G024082F00LogY ^ 2)) = q11EdgeS004G024082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00LogY ^ 2) 5 q11EdgeS004G024082F00LogP5 q11EdgeS004G024082F00LogP6 q11EdgeS004G024082F00LogP5_exact hBridge19
def q11EdgeS004G024082F00LogPositive : QI := ⟨((2143659321371 : Rat) / 1099511627776), ((2143659321373 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082F00LogPositive_exact : logPos q11EdgeS004G024082F00LogArgument q11EdgeS004G024082F00LogK = q11EdgeS004G024082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082F00LogArgument q11EdgeS004G024082F00LogK q11EdgeS004G024082F00LogDown q11EdgeS004G024082F00LogUp q11EdgeS004G024082F00LogY q11EdgeS004G024082F00LogH0 q11EdgeS004G024082F00LogP6 q11EdgeS004G024082F00LogPositive
    q11EdgeS004G024082F00LogDown_exact q11EdgeS004G024082F00LogUp_exact q11EdgeS004G024082F00LogY_exact q11EdgeS004G024082F00LogH0_exact q11EdgeS004G024082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F00LogDown = N3.frac (482837162151) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082F00LogUp = N3.frac (965674324303) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082F00LogY = N3.frac (-66918651737) (1032592976039) := rfl
  have hBridge7 : q11EdgeS004G024082F00LogH0 = N3.frac (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484) (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495) := rfl
  have hBridge8 : q11EdgeS004G024082F00LogP6 = N3.frac (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481) (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (482837162151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482837162150 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1032592976039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032592976038 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-66918651737 : Int) * 1 < (0 : Int) * 1032592976039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66918651736 rfl
  have hBridge16 : q11EdgeS004G024082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082F00LogY) = N3.frac (66918651737) (1032592976039) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66918651737) (1032592976039))
  have hInt18 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-66918651737 : Int) * (683134104499781172858239222376958565871354143326291438577697165777231727852387061473128017778078385229289240661743132906484 : Int) * (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) = (-45714413228688220899209907393277387602824121861844079533945643252098524920100652710845064005708372014246131587884368130320307385162708 : Int) * 1032592976039 * 682176672499606279253736585319549772095990472297623804547507591654119884655055811776006701174038024035255829798604650642495 := rfl
  have hBridge22 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0) = N3.frac (-45714413228688220899209907393277387602824121861844079533945643252098524920100652710845064005708372014246131587884368130320307385162708) (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45714413228688220899209907393277387602824121861844079533945643252098524920100652710845064005708372014246131587884368130320307385162708 : Int) * (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) = (-91428826457376441798419814786554775205648243723688159067891286504197049840201305421690128011416744028492263175768736260640614770325416 : Int) * 1 * 704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) = N3.frac (-91428826457376441798419814786554775205648243723688159067891286504197049840201305421690128011416744028492263175768736260640614770325416) (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1517326926939204721483482808857944623372276923416855395291771414305888959438372877450476384723259185181928647049635359045750983301936187363918720704023827719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66918651737 : Int) * (8064290939568587346312103070542736854459366469228025129704370130595780851646307504422308248290612223130690289114349724170840120481 : Int) * (1517326926939204721483482808857944623372276923416855395291771414305888959438372877450476384723259185181928647049635359045750983301936187363918720704023827719 : Int) = (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * 1032592976039 * 1469433709262319063869220397802749558755442948728128013424889326171746374263226412702434027236559720816561915038427923956023785956540595053993121 := rfl
  have hBridge32 : ((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) = N3.frac (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497) (1517326926939204721483482808857944623372276923416855395291771414305888959438372877450476384723259185181928647049635359045750983301936187363918720704023827719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1032592976039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-66918651737 : Int) * (-66918651737 : Int) * (1066248254165078828129521 : Int) = (4478105950297893117169 : Int) * 1032592976039 * 1032592976039 := rfl
  have hBridge37 : (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) = N3.frac (4478105950297893117169) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082F00LogY ^ 2) = (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogY) := pow_two q11EdgeS004G024082F00LogY
  have hBridge39 : (q11EdgeS004G024082F00LogY ^ 2) = N3.frac (4478105950297893117169) (1066248254165078828129521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1066248254165078828129521 - (4478105950297893117169 : Int) * 1) * (1066248254165078828129521 : Int) = (1061770148214780935012352 : Int) * 1 * 1066248254165078828129521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2)) = N3.frac (1061770148214780935012352) (1066248254165078828129521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1517326926939204721483482808857944623372276923416855395291771414305888959438372877450476384723259185181928647049635359045750983301936187363918720704023827719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1066248254165078828129521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1510954348401766205403671278112456513357470928225324827110807971737989073141496572725130765343054179103039667123634020107036518457162499917438399032514838528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1061770148214780935012352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * 1066248254165078828129521 * (1510954348401766205403671278112456513357470928225324827110807971737989073141496572725130765343054179103039667123634020107036518457162499917438399032514838528 : Int) = (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * 1517326926939204721483482808857944623372276923416855395291771414305888959438372877450476384723259185181928647049635359045750983301936187363918720704023827719 * (1061770148214780935012352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))) = N3.frac (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497) (1510954348401766205403671278112456513357470928225324827110807971737989073141496572725130765343054179103039667123634020107036518457162499917438399032514838528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1510954348401766205403671278112456513357470928225324827110807971737989073141496572725130765343054179103039667123634020107036518457162499917438399032514838528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * (755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 : Int) = (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * 1 * 1510954348401766205403671278112456513357470928225324827110807971737989073141496572725130765343054179103039667123634020107036518457162499917438399032514838528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2)))) = N3.frac (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497) (755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G024082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G024082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((965674324303 : Int) * 549755813888 - (482837162151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G024082F00LogUp - q11EdgeS004G024082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (965674324302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (482837162151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (965674324302 : Int) = (1 : Int) * 1099511627776 * (482837162151 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082F00LogUp - q11EdgeS004G024082F00LogDown) / q11EdgeS004G024082F00LogDown) = N3.frac (1) (965674324302) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-91428826457376441798419814786554775205648243723688159067891286504197049840201305421690128011416744028492263175768736260640614770325416 : Int) * 755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 - (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * 704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305) * (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) = (-16179399769792100564763515586558935271179221102473591071328739180877100897635564048104245019788014006252258753178008766108377964429423454079134336632557630077 : Int) * 704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 * 755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) = N3.frac (-16179399769792100564763515586558935271179221102473591071328739180877100897635564048104245019788014006252258753178008766108377964429423454079134336632557630077) (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16179399769792100564763515586558935271179221102473591071328739180877100897635564048104245019788014006252258753178008766108377964429423454079134336632557630077 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560) * (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 : Int) = (23177218675728092542703952836623547763083309107688075853227264580694575761795351773583316116547300549460350000385636284693952725007667150153184885425549095022387835640256531 : Int) * 124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogK : Rat) * L2.lo)) = N3.frac (23177218675728092542703952836623547763083309107688075853227264580694575761795351773583316116547300549460350000385636284693952725007667150153184885425549095022387835640256531) (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-91428826457376441798419814786554775205648243723688159067891286504197049840201305421690128011416744028492263175768736260640614770325416 : Int) * 755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 + (539651476890834809652924636685697751138401200171925540894970998536284267132892514990446033041022004926197999293651011361010461113175159925497 : Int) * 704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305) * (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) = (-16179399769791922479776141611071749806049114822215715398932682445448605557206047074296091165258067159061355215916383120768611059595674320626966988829782216067 : Int) * 704410840440750696950387564646087536976183000569192550485760525826073210431251489629429781620506878521511829150465634216519805490177305 * 755477174200883102701835639056228256678735464112662413555403985868994536570748286362565382671527089551519833561817010053518259228581249958719199516257419264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) = N3.frac (-16179399769791922479776141611071749806049114822215715398932682445448605557206047074296091165258067159061355215916383120768611059595674320626966988829782216067) (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965674324302 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16179399769791922479776141611071749806049114822215715398932682445448605557206047074296091165258067159061355215916383120768611059595674320626966988829782216067 : Int) * 965674324302 + (1 : Int) * 124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560) * (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) = (-16179399769662837828143463276390528620996100132693970472282833639498176954662655167185522580540853972023979261732151093518333113478048671666259030463215078787 : Int) * 124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 * 965674324302 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogUp - q11EdgeS004G024082F00LogDown) / q11EdgeS004G024082F00LogDown)) = N3.frac (-16179399769662837828143463276390528620996100132693970472282833639498176954662655167185522580540853972023979261732151093518333113478048671666259030463215078787) (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16179399769662837828143463276390528620996100132693970472282833639498176954662655167185522580540853972023979261732151093518333113478048671666259030463215078787 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560) * (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 : Int) = (23177218675740419997937909508471639249634644405378701385959453720643868119972807089547430757245702995823584458914943038035441293176733980062449149006585688461448619385120749 : Int) * 124653733743145711945802880444277662351991351578589298236641657668384098534173467249823288140801969776000772537699806658830512772715906243188667920182474178560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogUp - q11EdgeS004G024082F00LogDown) / q11EdgeS004G024082F00LogDown)) + ((q11EdgeS004G024082F00LogK : Rat) * L2.hi)) = N3.frac (23177218675740419997937909508471639249634644405378701385959453720643868119972807089547430757245702995823584458914943038035441293176733980062449149006585688461448619385120749) (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2143659321371 : Int) * 11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 ≤ (23177218675728092542703952836623547763083309107688075853227264580694575761795351773583316116547300549460350000385636284693952725007667150153184885425549095022387835640256531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2898946371934915963555855946598795518230896467580826395253678211274072591897471899119208746394268188886727736753440033269505270727099314027660311207972327200005554025005056 rfl
  have hInt115 : (23177218675728092542703952836623547763083309107688075853227264580694575761795351773583316116547300549460350000385636284693952725007667150153184885425549095022387835640256531 : Int) * 1099511627776 < ((2143659321371 : Int)+1) * 11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8988960059563202622584097709052074075579313910931489186701435930989730750366080504313950904484825913591373281932836083943792837632800802243231633694683672799994445974994943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogK : Rat) * L2.lo))) = N3.frac (2143659321371) 1099511627776 := root129_rdn_cert (2143659321371 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2143659321373 : Int)-1) * 11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 < (23177218675740419997937909508471639249634644405378701385959453720643868119972807089547430757245702995823584458914943038035441293176733980062449149006585688461448619385120749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4565220311060268550166446867974211674605899239104960750854474908021788370842006892659900379095624944300662085396986698522417286830472030288228103908960523121982967302324223 rfl
  have hInt119 : (23177218675740419997937909508471639249634644405378701385959453720643868119972807089547430757245702995823584458914943038035441293176733980062449149006585688461448619385120749 : Int) * 1099511627776 ≤ (2143659321373 : Int) * 11887906431498118586139953655650869593810210378512315581955114142263803342263552403433159650879094102478101018686276117213298108359900116270891944902656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7322686120437850035973506787676657919204311139407354831100639234242014971421545510773259271783469158177438933289289418690880821529428085982663840993695476878017032697675776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogUp - q11EdgeS004G024082F00LogDown) / q11EdgeS004G024082F00LogDown)) + ((q11EdgeS004G024082F00LogK : Rat) * L2.hi))) = N3.frac (2143659321373) 1099511627776 := root129_rup_cert (2143659321373 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082F00LogPositive.lo = N3.frac (2143659321371) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082F00LogPositive.hi = N3.frac (2143659321373) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2143659321371 : Int) * 1099511627776 = (2143659321371 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogK : Rat) * L2.lo))) = q11EdgeS004G024082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2143659321373 : Int) * 1099511627776 = (2143659321373 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082F00LogY * q11EdgeS004G024082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F00LogY) * q11EdgeS004G024082F00LogP6) / ((1 : Rat) - (q11EdgeS004G024082F00LogY ^ 2))))) + ((q11EdgeS004G024082F00LogUp - q11EdgeS004G024082F00LogDown) / q11EdgeS004G024082F00LogDown)) + ((q11EdgeS004G024082F00LogK : Rat) * L2.hi))) = q11EdgeS004G024082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082F00LogValue : QI := ⟨((2143659321371 : Rat) / 1099511627776), ((2143659321373 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082F00LogValue_exact : logI q11EdgeS004G024082F00LogArgument = q11EdgeS004G024082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082F00LogArgument q11EdgeS004G024082F00LogK q11EdgeS004G024082F00LogPositive q11EdgeS004G024082F00LogValue q11EdgeS004G024082F00LogK_exact q11EdgeS004G024082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F00LogArgument = N3.frac (243586395418446439099163550148853628060426601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (243586395418446439099163550148853628060426601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243586395418446439099163550148853628060426600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F00LogPositive.lo = N3.frac (2143659321371) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082F00LogPositive.hi = N3.frac (2143659321373) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082F00LogValue.lo = N3.frac (2143659321371) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082F00LogValue.hi = N3.frac (2143659321373) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2143659321371 : Int) * 1099511627776 = (2143659321371 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082F00LogPositive.lo = q11EdgeS004G024082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2143659321373 : Int) * 1099511627776 = (2143659321373 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082F00LogPositive.hi = q11EdgeS004G024082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082F00AtanMagnitude : Rat := ((14842614293541122387949 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082F00AtanReduced : Rat := ((4825266453950000000000 : Rat) / 14842614293541122387949)
def q11EdgeS004G024082F00AtanRatio : Rat := ((4458451522258877612051 : Rat) / 64195723628114489551796)
def q11EdgeS004G024082F00AtanDown : Rat := ((38181042393 : Rat) / 549755813888)
def q11EdgeS004G024082F00AtanUp : Rat := ((76362084787 : Rat) / 1099511627776)
def q11EdgeS004G024082F00AtanIndex : Nat := 1
theorem q11EdgeS004G024082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082F00AtanArgument = q11EdgeS004G024082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082F00AtanArgument = N3.frac (14842614293541122387949) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (14842614293541122387949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14842614293541122387949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082F00AtanMagnitude = N3.frac (14842614293541122387949) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14842614293541122387949 : Int) * 4825266453950000000000 = (14842614293541122387949 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082F00AtanArgument = q11EdgeS004G024082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082F00AtanMagnitude = q11EdgeS004G024082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G024082F00AtanMagnitude = N3.frac (14842614293541122387949) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (14842614293541122387949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10017347839591122387948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (14842614293541122387949 : Int) = (4825266453950000000000 : Int) * 1 * (14842614293541122387949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082F00AtanMagnitude) = N3.frac (4825266453950000000000) (14842614293541122387949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082F00AtanReduced = N3.frac (4825266453950000000000) (14842614293541122387949) := rfl
  have hInt14 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 14842614293541122387949 = (4825266453950000000000 : Int) * 14842614293541122387949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082F00AtanMagnitude) = q11EdgeS004G024082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082F00AtanIndex_exact : atIdx q11EdgeS004G024082F00AtanReduced = q11EdgeS004G024082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G024082F00AtanReduced = N3.frac (4825266453950000000000) (14842614293541122387949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14842614293541122387949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14842614293541122387948 rfl
  have hInt12 : (1 : Int) * 14842614293541122387949 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23759517338058877612051 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14842614293541122387949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14842614293541122387948 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4825266453950000000000 : Int) * 8 < (3 : Int) * 14842614293541122387949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5925711249023367163846 rfl
  have hBridge25 : q11EdgeS004G024082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G024082F00AtanIndex]
theorem q11EdgeS004G024082F00AtanRatio_exact : (q11EdgeS004G024082F00AtanReduced - (q11EdgeS004G024082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082F00AtanReduced * ((q11EdgeS004G024082F00AtanIndex : Rat) / 4)) = q11EdgeS004G024082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G024082F00AtanReduced = N3.frac (4825266453950000000000) (14842614293541122387949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G024082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G024082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59370457174164489551796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 4 - (1 : Int) * 14842614293541122387949) * (59370457174164489551796 : Int) = (4458451522258877612051 : Int) * 14842614293541122387949 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082F00AtanReduced - ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4458451522258877612051) (59370457174164489551796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (14842614293541122387949 : Int) = (1206316613487500000000 : Int) * 14842614293541122387949 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082F00AtanReduced * ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206316613487500000000) (14842614293541122387949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14842614293541122387949 + (1206316613487500000000 : Int) * 1) * (14842614293541122387949 : Int) = (16048930907028622387949 : Int) * 1 * 14842614293541122387949 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082F00AtanReduced * ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16048930907028622387949) (14842614293541122387949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59370457174164489551796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14842614293541122387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64195723628114489551796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16048930907028622387949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4458451522258877612051 : Int) * 14842614293541122387949 * (64195723628114489551796 : Int) = (4458451522258877612051 : Int) * 59370457174164489551796 * (16048930907028622387949 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082F00AtanReduced - ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F00AtanReduced * ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4458451522258877612051) (64195723628114489551796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082F00AtanRatio = N3.frac (4458451522258877612051) (64195723628114489551796) := rfl
  have hInt35 : (64195723628114489551796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (64195723628114489551796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4458451522258877612051 : Int) * 64195723628114489551796 = (4458451522258877612051 : Int) * 64195723628114489551796 := rfl
  have hBridge38 : ((q11EdgeS004G024082F00AtanReduced - ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F00AtanReduced * ((q11EdgeS004G024082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082F00AtanDown_exact : rdn q11EdgeS004G024082F00AtanRatio = q11EdgeS004G024082F00AtanDown := by
  have hBridge1 : q11EdgeS004G024082F00AtanRatio = N3.frac (4458451522258877612051) (64195723628114489551796) := rfl
  have hInt2 : 0 < (64195723628114489551796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76362084786 : Int) * 64195723628114489551796 ≤ (4458451522258877612051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10541435223601553352920 rfl
  have hInt4 : (4458451522258877612051 : Int) * 1099511627776 < ((76362084786 : Int)+1) * 64195723628114489551796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53654288404512936198875 rfl
  have hBridge5 : (rdn q11EdgeS004G024082F00AtanRatio) = N3.frac (76362084786) 1099511627776 := root129_rdn_cert (76362084786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76362084786 : Int) * 549755813888 = (38181042393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082F00AtanRatio) = q11EdgeS004G024082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082F00AtanUp_exact : rup q11EdgeS004G024082F00AtanRatio = q11EdgeS004G024082F00AtanUp := by
  have hBridge1 : q11EdgeS004G024082F00AtanRatio = N3.frac (4458451522258877612051) (64195723628114489551796) := rfl
  have hInt2 : 0 < (64195723628114489551796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76362084787 : Int)-1) * 64195723628114489551796 < (4458451522258877612051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10541435223601553352919 rfl
  have hInt4 : (4458451522258877612051 : Int) * 1099511627776 ≤ (76362084787 : Int) * 64195723628114489551796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53654288404512936198876 rfl
  have hBridge5 : (rup q11EdgeS004G024082F00AtanRatio) = N3.frac (76362084787) 1099511627776 := root129_rup_cert (76362084787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F00AtanUp = N3.frac (76362084787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76362084787 : Int) * 1099511627776 = (76362084787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082F00AtanRatio) = q11EdgeS004G024082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082F00AtanH0 : Rat := ((969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G024082F00AtanH1 : Rat := ((3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G024082F00AtanH2 : Rat := ((2118441423559409490007912821099633390189198823056992781224554459149002093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G024082F00AtanH3 : Rat := ((1001027754441375441045918881087783742445763114535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G024082F00AtanH4 : Rat := ((3311425875956285661943943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G024082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F00AtanP1 : Rat := ((1457791998216063166449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G024082F00AtanP2 : Rat := ((2125157510062782314270471842099968279269601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G024082F00AtanP3 : Rat := ((3098037613118296796186452386705927659198466714474245917008816849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G024082F00AtanP4 : Rat := ((4516294442576244713338088431949719811214052032874257734554660451010208937046042699201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G024082F00AtanP5 : Rat := ((6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G024082F00AtanP6 : Rat := ((9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G024082F00AtanH6_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 6 0 = q11EdgeS004G024082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082F00AtanH5_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 5 1 = q11EdgeS004G024082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1457791998216063166449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH6)) = q11EdgeS004G024082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F00AtanDown ^ 2) 5 0 q11EdgeS004G024082F00AtanH6 q11EdgeS004G024082F00AtanH5 q11EdgeS004G024082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3e16c15af8010e9 : q11EdgeS004G024082F00AtanH4 = N3.frac (3311425875956285661943943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanH4_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 4 2 = q11EdgeS004G024082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH4 = N3.frac (3311425875956285661943943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3e16c15af8010e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1457791998216063166449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1457791998216063166449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH5) = N3.frac (-1457791998216063166449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1457791998216063166449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311425875956285661943943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH5)) = N3.frac (3311425875956285661943943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311425875956285661943943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311425875956285661943943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH5)) = q11EdgeS004G024082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F00AtanDown ^ 2) 4 1 q11EdgeS004G024082F00AtanH5 q11EdgeS004G024082F00AtanH4 q11EdgeS004G024082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_53c0f6aef68ce05f : q11EdgeS004G024082F00AtanH3 = N3.frac (1001027754441375441045918881087783742445763114535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanH3_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 3 3 = q11EdgeS004G024082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH3 = N3.frac (1001027754441375441045918881087783742445763114535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53c0f6aef68ce05f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F00AtanH4 = N3.frac (3311425875956285661943943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3e16c15af8010e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1457791998216063166449 : Int) * (3311425875956285661943943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-536374460517187888444920200665833366812929823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH4) = N3.frac (-536374460517187888444920200665833366812929823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-536374460517187888444920200665833366812929823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001027754441375441045918881087783742445763114535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH4)) = N3.frac (1001027754441375441045918881087783742445763114535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001027754441375441045918881087783742445763114535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001027754441375441045918881087783742445763114535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH4)) = q11EdgeS004G024082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F00AtanDown ^ 2) 3 2 q11EdgeS004G024082F00AtanH4 q11EdgeS004G024082F00AtanH3 q11EdgeS004G024082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c33926e93bc9eefb : q11EdgeS004G024082F00AtanH2 = N3.frac (2118441423559409490007912821099633390189198823056992781224554459149002093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanH2_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 2 4 = q11EdgeS004G024082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH2 = N3.frac (2118441423559409490007912821099633390189198823056992781224554459149002093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c33926e93bc9eefb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F00AtanH3 = N3.frac (1001027754441375441045918881087783742445763114535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53c0f6aef68ce05f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1457791998216063166449 : Int) * (1001027754441375441045918881087783742445763114535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1459290250416831304398396896338089833148548074297255553100600356236215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH3) = N3.frac (-1459290250416831304398396896338089833148548074297255553100600356236215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1459290250416831304398396896338089833148548074297255553100600356236215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118441423559409490007912821099633390189198823056992781224554459149002093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH3)) = N3.frac (2118441423559409490007912821099633390189198823056992781224554459149002093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118441423559409490007912821099633390189198823056992781224554459149002093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118441423559409490007912821099633390189198823056992781224554459149002093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH3)) = q11EdgeS004G024082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F00AtanDown ^ 2) 2 3 q11EdgeS004G024082F00AtanH3 q11EdgeS004G024082F00AtanH2 q11EdgeS004G024082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3dd9764ac4d95fbf : q11EdgeS004G024082F00AtanH1 = N3.frac (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanH1_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 1 5 = q11EdgeS004G024082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH1 = N3.frac (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3dd9764ac4d95fbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F00AtanH2 = N3.frac (2118441423559409490007912821099633390189198823056992781224554459149002093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c33926e93bc9eefb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1457791998216063166449 : Int) * (2118441423559409490007912821099633390189198823056992781224554459149002093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3088246955954352994049769469960380987143756998680829003321038061965745493013627824112108377757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH2) = N3.frac (-3088246955954352994049769469960380987143756998680829003321038061965745493013627824112108377757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3088246955954352994049769469960380987143756998680829003321038061965745493013627824112108377757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH2)) = N3.frac (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH2)) = q11EdgeS004G024082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F00AtanDown ^ 2) 1 4 q11EdgeS004G024082F00AtanH2 q11EdgeS004G024082F00AtanH1 q11EdgeS004G024082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_177a4cbc493f4024 : q11EdgeS004G024082F00AtanH0 = N3.frac (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanH0_exact : hsum (-q11EdgeS004G024082F00AtanDown ^ 2) 0 6 = q11EdgeS004G024082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge8 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (-1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F00AtanH0 = N3.frac (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_177a4cbc493f4024
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F00AtanH1 = N3.frac (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3dd9764ac4d95fbf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1457791998216063166449 : Int) * (3203059512372568119619738804384171841890292327079392342793204928827987897995750568710634000923689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1556464842315524993353122997470774532280716973304166003296476470606101526087524721588241637558430186099505278718036787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH1) = N3.frac (-1556464842315524993353122997470774532280716973304166003296476470606101526087524721588241637558430186099505278718036787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1556464842315524993353122997470774532280716973304166003296476470606101526087524721588241637558430186099505278718036787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH1)) = N3.frac (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F00AtanDown ^ 2)) * q11EdgeS004G024082F00AtanH1)) = q11EdgeS004G024082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F00AtanDown ^ 2) 0 5 q11EdgeS004G024082F00AtanH1 q11EdgeS004G024082F00AtanH0 q11EdgeS004G024082F00AtanH1_exact hBridge33
theorem q11EdgeS004G024082F00AtanP0_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8132d6ab34f38dff : q11EdgeS004G024082F00AtanP1 = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanP1_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP1 = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8132d6ab34f38dff
  have hBridge2 : q11EdgeS004G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge10 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1457791998216063166449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00AtanP0 * (q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1457791998216063166449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1457791998216063166449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F00AtanP0 * (q11EdgeS004G024082F00AtanDown ^ 2)) = q11EdgeS004G024082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00AtanDown ^ 2) 0 q11EdgeS004G024082F00AtanP0 q11EdgeS004G024082F00AtanP1 q11EdgeS004G024082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b27529bce93a21c8 : q11EdgeS004G024082F00AtanP2 = N3.frac (2125157510062782314270471842099968279269601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanP2_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP2 = N3.frac (2125157510062782314270471842099968279269601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b27529bce93a21c8
  have hBridge2 : q11EdgeS004G024082F00AtanP1 = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8132d6ab34f38dff
  have hBridge3 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge10 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1457791998216063166449 : Int) * (1457791998216063166449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2125157510062782314270471842099968279269601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00AtanP1 * (q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (2125157510062782314270471842099968279269601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2125157510062782314270471842099968279269601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2125157510062782314270471842099968279269601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F00AtanP1 * (q11EdgeS004G024082F00AtanDown ^ 2)) = q11EdgeS004G024082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00AtanDown ^ 2) 1 q11EdgeS004G024082F00AtanP1 q11EdgeS004G024082F00AtanP2 q11EdgeS004G024082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_59f89be3c4af2ba0 : q11EdgeS004G024082F00AtanP3 = N3.frac (3098037613118296796186452386705927659198466714474245917008816849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanP3_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP3 = N3.frac (3098037613118296796186452386705927659198466714474245917008816849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_59f89be3c4af2ba0
  have hBridge2 : q11EdgeS004G024082F00AtanP2 = N3.frac (2125157510062782314270471842099968279269601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b27529bce93a21c8
  have hBridge3 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge10 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2125157510062782314270471842099968279269601 : Int) * (1457791998216063166449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3098037613118296796186452386705927659198466714474245917008816849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00AtanP2 * (q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (3098037613118296796186452386705927659198466714474245917008816849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3098037613118296796186452386705927659198466714474245917008816849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3098037613118296796186452386705927659198466714474245917008816849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F00AtanP2 * (q11EdgeS004G024082F00AtanDown ^ 2)) = q11EdgeS004G024082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00AtanDown ^ 2) 2 q11EdgeS004G024082F00AtanP2 q11EdgeS004G024082F00AtanP3 q11EdgeS004G024082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_641b3c97a0aa4aad : q11EdgeS004G024082F00AtanP4 = N3.frac (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanP4_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP4 = N3.frac (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_641b3c97a0aa4aad
  have hBridge2 : q11EdgeS004G024082F00AtanP3 = N3.frac (3098037613118296796186452386705927659198466714474245917008816849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_59f89be3c4af2ba0
  have hBridge3 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge10 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3098037613118296796186452386705927659198466714474245917008816849 : Int) * (1457791998216063166449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00AtanP3 * (q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F00AtanP3 * (q11EdgeS004G024082F00AtanDown ^ 2)) = q11EdgeS004G024082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00AtanDown ^ 2) 3 q11EdgeS004G024082F00AtanP3 q11EdgeS004G024082F00AtanP4 q11EdgeS004G024082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_252e849130e08d48 : q11EdgeS004G024082F00AtanP5 = N3.frac (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanP5_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP5 = N3.frac (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_252e849130e08d48
  have hBridge2 : q11EdgeS004G024082F00AtanP4 = N3.frac (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_641b3c97a0aa4aad
  have hBridge3 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge10 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4516294442576244713338088431949719811214052032874257734554660451010208937046042699201 : Int) * (1457791998216063166449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00AtanP4 * (q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F00AtanP4 * (q11EdgeS004G024082F00AtanDown ^ 2)) = q11EdgeS004G024082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00AtanDown ^ 2) 4 q11EdgeS004G024082F00AtanP4 q11EdgeS004G024082F00AtanP5 q11EdgeS004G024082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3d56319166ad540 : q11EdgeS004G024082F00AtanP6 = N3.frac (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanP6_exact : (q11EdgeS004G024082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G024082F00AtanP6 = N3.frac (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3d56319166ad540
  have hBridge2 : q11EdgeS004G024082F00AtanP5 = N3.frac (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_252e849130e08d48
  have hBridge3 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38181042393 : Int) * (38181042393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1457791998216063166449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F00AtanDown ^ 2) = (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanDown) := pow_two q11EdgeS004G024082F00AtanDown
  have hBridge10 : (q11EdgeS004G024082F00AtanDown ^ 2) = N3.frac (1457791998216063166449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6583817899975324925873114018583992770413749439848980446770049667878162864649102988224785279692226902307249 : Int) * (1457791998216063166449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F00AtanP5 * (q11EdgeS004G024082F00AtanDown ^ 2)) = N3.frac (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F00AtanP5 * (q11EdgeS004G024082F00AtanDown ^ 2)) = q11EdgeS004G024082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F00AtanDown ^ 2) 5 q11EdgeS004G024082F00AtanP5 q11EdgeS004G024082F00AtanP6 q11EdgeS004G024082F00AtanP5_exact hBridge19
def q11EdgeS004G024082F00AtanSeries : QI := ⟨((11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291 : Rat) / (385 * 2 ^ 507)), ((11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS004G024082F00AtanShifted : QI := ⟨((4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291 : Rat) / (36716461181640625 * 2 ^ 507)), ((4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G024082F00AtanPositive : QI := ⟨((19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243 : Rat) / (36716461181640625 * 2 ^ 507)), ((19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789 : Rat) / (36716461181640625 * 2 ^ 507))⟩
def q11EdgeS004G024082F00AtanValue : QI := ⟨((1381512274327 : Rat) / 1099511627776), ((1381512274329 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a040ef30ee8424d3 : q11EdgeS004G024082F00AtanSeries.lo = N3.frac (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b975664977949d0 : q11EdgeS004G024082F00AtanSeries.hi = N3.frac (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanSeries_exact : atser q11EdgeS004G024082F00AtanRatio = q11EdgeS004G024082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082F00AtanRatio q11EdgeS004G024082F00AtanDown q11EdgeS004G024082F00AtanUp q11EdgeS004G024082F00AtanH0 q11EdgeS004G024082F00AtanP6 q11EdgeS004G024082F00AtanSeries
    q11EdgeS004G024082F00AtanDown_exact q11EdgeS004G024082F00AtanUp_exact q11EdgeS004G024082F00AtanH0_exact q11EdgeS004G024082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F00AtanDown = N3.frac (38181042393) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082F00AtanUp = N3.frac (76362084787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082F00AtanH0 = N3.frac (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_177a4cbc493f4024
  have hBridge7 : q11EdgeS004G024082F00AtanP6 = N3.frac (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3d56319166ad540
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38181042393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38181042393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G024082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (38181042393 : Int) * (969308967836844442797202425070067869624884058650964439894949473010008482923603744743659278882805891203375808402441909453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (37009226792893631177786449293402667325534895251062371669964566295588143199795731158391205844972221410826237525324280149544860441029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanH0) = N3.frac (37009226792893631177786449293402667325534895251062371669964566295588143199795731158391205844972221410826237525324280149544860441029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38181042393 : Int) * (9597837052295713617180043042085149172450283591829744611580114127588767088844976085788990002926875349897261970278188802826288801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (366455423374808799589738596503417763669053145504523787453103656221244927089793229336580632154404221813454067481818232683968450925842140793 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) = N3.frac (366455423374808799589738596503417763669053145504523787453103656221244927089793229336580632154404221813454067481818232683968450925842140793) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (366455423374808799589738596503417763669053145504523787453103656221244927089793229336580632154404221813454067481818232683968450925842140793 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28188878721139138429979892038724443359157934269578752881007973555480379006907171487429279396492632447188774421678325591074496225064780061 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) / (13 : Rat)) = N3.frac (28188878721139138429979892038724443359157934269578752881007973555480379006907171487429279396492632447188774421678325591074496225064780061) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((37009226792893631177786449293402667325534895251062371669964566295588143199795731158391205844972221410826237525324280149544860441029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (28188878721139138429979892038724443359157934269578752881007973555480379006907171487429279396492632447188774421678325591074496225064780061 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanH0) - ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) / (13 : Rat))) = N3.frac (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((37009226792893631177786449293402667325534895251062371669964566295588143199795731158391205844972221410826237525324280149544860441029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (28188878721139138429979892038724443359157934269578752881007973555480379006907171487429279396492632447188774421678325591074496225064780061 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (11185352458475667595648139428440989607635510293505196293006751117989668056179022057645749427110430176572507985776376436454016942918962047543776986652847261 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanH0) + ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) / (13 : Rat))) = N3.frac (11185352458475667595648139428440989607635510293505196293006751117989668056179022057645749427110430176572507985776376436454016942918962047543776986652847261) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76362084787 : Int) * 549755813888 - (38181042393 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G024082F00AtanUp - q11EdgeS004G024082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((11185352458475667595648139428440989607635510293505196293006751117989668056179022057645749427110430176572507985776376436454016942918962047543776986652847261 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanH0) + ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F00AtanUp - q11EdgeS004G024082F00AtanDown)) = N3.frac (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G024082F00AtanSeries.lo = N3.frac (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a040ef30ee8424d3
  have hBridge52 : q11EdgeS004G024082F00AtanSeries.hi = N3.frac (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b975664977949d0
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanH0) - ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) / (13 : Rat))) = q11EdgeS004G024082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanH0) + ((q11EdgeS004G024082F00AtanDown * q11EdgeS004G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F00AtanUp - q11EdgeS004G024082F00AtanDown)) = q11EdgeS004G024082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_067cb4fae605322f : q11EdgeS004G024082F00AtanShifted.lo = N3.frac (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb9dcf12b9a4e357 : q11EdgeS004G024082F00AtanShifted.hi = N3.frac (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanShifted_exact : atanS q11EdgeS004G024082F00AtanReduced = q11EdgeS004G024082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082F00AtanReduced q11EdgeS004G024082F00AtanRatio q11EdgeS004G024082F00AtanIndex q11EdgeS004G024082F00AtanSeries q11EdgeS004G024082F00AtanShifted
    q11EdgeS004G024082F00AtanIndex_exact q11EdgeS004G024082F00AtanRatio_exact q11EdgeS004G024082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082F00AtanSeries.lo = N3.frac (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a040ef30ee8424d3
  have hBridge9 : q11EdgeS004G024082F00AtanSeries.hi = N3.frac (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b975664977949d0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (11185352458475645890211524151304398523118640475683809741397363542349949680039384337753914108588384856027372686449392101097712250608256920181683686772200291 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G024082F00AtanSeries.lo) = N3.frac (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (11185352458622380631765285059432434301662654950208469032865883673297379900595009376914012337723994367207205789596754044911260784449082588392962288147344541 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197 : Int) * 1000000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G024082F00AtanSeries.hi) = N3.frac (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082F00AtanShifted.lo = N3.frac (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_067cb4fae605322f
  have hBridge21 : q11EdgeS004G024082F00AtanShifted.hi = N3.frac (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb9dcf12b9a4e357
  have hInt22 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G024082F00AtanSeries.lo) = q11EdgeS004G024082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G024082F00AtanSeries.hi) = q11EdgeS004G024082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_556b3dbe1e6cdf96 : q11EdgeS004G024082F00AtanPositive.lo = N3.frac (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67e74679619c6747 : q11EdgeS004G024082F00AtanPositive.hi = N3.frac (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F00AtanPositive_exact : atanP q11EdgeS004G024082F00AtanMagnitude = q11EdgeS004G024082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082F00AtanMagnitude q11EdgeS004G024082F00AtanReduced q11EdgeS004G024082F00AtanShifted q11EdgeS004G024082F00AtanPositive
    q11EdgeS004G024082F00AtanReduced_exact q11EdgeS004G024082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F00AtanMagnitude = N3.frac (14842614293541122387949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (14842614293541122387949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10017347839591122387948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082F00AtanShifted.lo = N3.frac (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_067cb4fae605322f
  have hBridge24 : q11EdgeS004G024082F00AtanShifted.hi = N3.frac (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb9dcf12b9a4e357
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (4835464419720982691921147703995094647786094324306744142412801381104717467816210246660014938161161406988198048839315456269575824086993015489855978167476695865261457885197 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F00AtanShifted.hi) = N3.frac (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) - (4835464419706988976455946680278904355308246800517911719783350356953350787078991558038527017771103439295906006732019174689381357932089795426651493782910702142409126754291 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) = (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F00AtanShifted.lo) = N3.frac (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082F00AtanPositive.lo = N3.frac (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_556b3dbe1e6cdf96
  have hBridge46 : q11EdgeS004G024082F00AtanPositive.hi = N3.frac (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67e74679619c6747
  have hInt47 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F00AtanShifted.hi) = q11EdgeS004G024082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) = (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F00AtanShifted.lo) = q11EdgeS004G024082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082F00AtanValue_exact : atanI q11EdgeS004G024082F00AtanArgument = q11EdgeS004G024082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082F00AtanArgument q11EdgeS004G024082F00AtanMagnitude q11EdgeS004G024082F00AtanPositive q11EdgeS004G024082F00AtanValue
    q11EdgeS004G024082F00AtanMagnitude_exact q11EdgeS004G024082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F00AtanArgument = N3.frac (14842614293541122387949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (14842614293541122387949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14842614293541122387949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F00AtanPositive.lo = N3.frac (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_556b3dbe1e6cdf96
  have hBridge10 : q11EdgeS004G024082F00AtanPositive.hi = N3.frac (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789) (((36716461181640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67e74679619c6747
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1381512274327 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) ≤ (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6641488001261212730594634540579163602525709172416191404521240520064322191513256058797075073972094682172081705775490024791987043092106458551224343730028649248127417581568 rfl
  have hInt13 : (19329629917114304736686466799904267724644620667525944991334300572304713824527270210204933508207077099086810324973214898976139419740351668720613869399688001132732123232243 : Int) * 1099511627776 < ((1381512274327 : Int)+1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8742488854695996985653876607841559952203382474636786426912684976969509737390548917155793401924793751703545410790801812836780581055426211438173643597971350751872582418431 rfl
  have hBridge14 : (rdn q11EdgeS004G024082F00AtanPositive.lo) = N3.frac (1381512274327) 1099511627776 := root129_rdn_cert (1381512274327 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1381512274329 : Int)-1) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) < (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6643764099655672856405204208423117194269401857915930112792305819199704112875615981497066064575582527010042513081151708111242845399820909135264737681305489213279923339263 rfl
  have hInt17 : (19329629917128298452228587707900244065703710747056881031737397054691345394421658526311590588241654091658866709459995622725712021478086347971962191904991658205531444299789 : Int) * 1099511627776 ≤ (1381512274329 : Int) * ((36716461181640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8740212756301536859843306939997606360459689789137047718641619677834127816028188994455802411321305906865584603485140129517524778747711760854133249646694510786720076660736 rfl
  have hBridge18 : (rup q11EdgeS004G024082F00AtanPositive.hi) = N3.frac (1381512274329) 1099511627776 := root129_rup_cert (1381512274329 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082F00AtanValue.lo = N3.frac (1381512274327) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082F00AtanValue.hi = N3.frac (1381512274329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1381512274327 : Int) * 1099511627776 = (1381512274327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082F00AtanPositive.lo) = q11EdgeS004G024082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1381512274329 : Int) * 1099511627776 = (1381512274329 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082F00AtanPositive.hi) = q11EdgeS004G024082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082F00 : EV := ⟨⟨((66398996825 : Rat) / 68719476736), ((1062383949205 : Rat) / 1099511627776)⟩, ⟨((2143659321371 : Rat) / 2199023255552), ((2143659321373 : Rat) / 2199023255552)⟩, ⟨((1381512274327 : Rat) / 1099511627776), ((1381512274329 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082F00AtU_exact : edge q11EdgeS004G024082F00U q11EdgeS004G024082Y = q11EdgeS004G024082F00 := by
  refine q11Edge082_exact q11EdgeS004G024082F00U q11EdgeS004G024082Y q11EdgeS004G024082F00LogArgument q11EdgeS004G024082F00AtanArgument q11EdgeS004G024082F00LogValue q11EdgeS004G024082F00AtanValue q11EdgeS004G024082F00
    q11EdgeS004G024082F00LogArgument_exact q11EdgeS004G024082F00AtanArgument_exact q11EdgeS004G024082F00LogValue_exact q11EdgeS004G024082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F00U = N3.frac (14842614293541122387949) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (14842614293541122387949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14842614293541122387949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082F00LogValue.lo = N3.frac (2143659321371) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082F00LogValue.hi = N3.frac (2143659321373) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2143659321371 : Int) * (2199023255552 : Int) = (2143659321371 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) = N3.frac (2143659321371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2143659321373 : Int) * (2199023255552 : Int) = (2143659321373 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) = N3.frac (2143659321373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082F00AtanValue.lo = N3.frac (1381512274327) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082F00AtanValue.hi = N3.frac (1381512274329) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2143659321371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-55363934181 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) - (1 : Rat)) = N3.frac (-55363934181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14842614293541122387949 : Int) * (-55363934181 : Int) * (12947797967307694453789829365760000 : Int) = (-821745520821580513303273983584769 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) - (1 : Rat))) = N3.frac (-821745520821580513303273983584769) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (1381512274327 : Int) * (10115467161959136292023304192 : Int) = (10415882551609754551158828125 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.lo) = N3.frac (10415882551609754551158828125) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-821745520821580513303273983584769 : Int) * 10115467161959136292023304192 + (10415882551609754551158828125 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (12510584145238905312180026016415231 : Int) * 12947797967307694453789829365760000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.lo)) = N3.frac (12510584145238905312180026016415231) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2143659321373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-55363934179 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) - (1 : Rat)) = N3.frac (-55363934179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14842614293541122387949 : Int) * (-55363934179 : Int) * (12947797967307694453789829365760000 : Int) = (-821745520791895284716191738808871 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) - (1 : Rat))) = N3.frac (-821745520791895284716191738808871) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (1381512274329 : Int) * (10115467161959136292023304192 : Int) = (10415882551624833508827421875 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.hi) = N3.frac (10415882551624833508827421875) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-821745520791895284716191738808871 : Int) * 10115467161959136292023304192 + (10415882551624833508827421875 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (12510584145287891606582908261191129 : Int) * 12947797967307694453789829365760000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.hi)) = N3.frac (12510584145287891606582908261191129) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1062383949200 : Int) * 12947797967307694453789829365760000 ≤ (12510584145238905312180026016415231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8165454835218016072499473737056256 rfl
  have hInt80 : (12510584145238905312180026016415231 : Int) * 1099511627776 < ((1062383949200 : Int)+1) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4782343132089678381290355628703743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.lo))) = N3.frac (1062383949200) 1099511627776 := root129_rdn_cert (1062383949200 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1062383949205 : Int)-1) * 12947797967307694453789829365760000 < (12510584145287891606582908261191129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10235263263614653156936638586159103 rfl
  have hInt84 : (12510584145287891606582908261191129 : Int) * 1099511627776 ≤ (1062383949205 : Int) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2712534703693041296853190779600896 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.hi))) = N3.frac (1062383949205) 1099511627776 := root129_rup_cert (1062383949205 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082F00.g.lo = N3.frac (66398996825) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1062383949200 : Int) * 68719476736 = (66398996825 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.lo))) = q11EdgeS004G024082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082F00.g.hi = N3.frac (1062383949205) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1062383949205 : Int) * 1099511627776 = (1062383949205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F00AtanValue.hi))) = q11EdgeS004G024082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082F00.l.lo = N3.frac (2143659321371) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2143659321371 : Int) * 2199023255552 = (2143659321371 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.lo) = q11EdgeS004G024082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082F00.l.hi = N3.frac (2143659321373) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2143659321373 : Int) * 2199023255552 = (2143659321373 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F00LogValue.hi) = q11EdgeS004G024082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082F00.a.lo = N3.frac (1381512274327) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1381512274327 : Int) * 1099511627776 = (1381512274327 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082F00AtanValue.lo = q11EdgeS004G024082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082F00.a.hi = N3.frac (1381512274329) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1381512274329 : Int) * 1099511627776 = (1381512274329 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082F00AtanValue.hi = q11EdgeS004G024082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082F00_exact : edge (q11EdgeS004G024082X + frequencyEdge 0) q11EdgeS004G024082Y = q11EdgeS004G024082F00 := by
  rw [q11EdgeS004G024082F00U_exact]
  exact q11EdgeS004G024082F00AtU_exact

end Li2Lean.P0.Q11Data
end
