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
def q11EdgeS004G024082F01U : Rat := ((20730591118987441392949 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082F01LogArgument : Rat := ((453040604494256184936005714958473061426916601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082F01AtanArgument : Rat := ((20730591118987441392949 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082F01U_exact : q11EdgeS004G024082X + frequencyEdge 1 = q11EdgeS004G024082F01U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 2 + (3 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (20730591118987441392949 : Int) * 5887976825446319005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G024082X + frequencyEdge 1) = N3.frac (20730591118987441392949) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082F01U = N3.frac (20730591118987441392949) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20730591118987441392949 : Int) * 5887976825446319005000 = (20730591118987441392949 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X + frequencyEdge 1) = q11EdgeS004G024082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082F01LogArgument_exact : q11EdgeS004G024082F01U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082F01LogArgument := by
  have hBridge1 : q11EdgeS004G024082F01U = N3.frac (20730591118987441392949) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20730591118987441392949 : Int) * (20730591118987441392949 : Int) * (34668271096992912541193318904224190025000000 : Int) = (429757408142640977465403214958473061426916601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082F01U * q11EdgeS004G024082F01U) = N3.frac (429757408142640977465403214958473061426916601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01U ^ 2) = (q11EdgeS004G024082F01U * q11EdgeS004G024082F01U) := pow_two q11EdgeS004G024082F01U
  have hBridge8 : (q11EdgeS004G024082F01U ^ 2) = N3.frac (429757408142640977465403214958473061426916601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((429757408142640977465403214958473061426916601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (453040604494256184936005714958473061426916601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082F01U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (453040604494256184936005714958473061426916601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082F01LogArgument = N3.frac (453040604494256184936005714958473061426916601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453040604494256184936005714958473061426916601 : Int) * 34668271096992912541193318904224190025000000 = (453040604494256184936005714958473061426916601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082F01U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082F01AtanArgument_exact : q11EdgeS004G024082F01U / q11EdgeS004G024082Y = q11EdgeS004G024082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G024082F01U = N3.frac (20730591118987441392949) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20730591118987441392949 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (20730591118987441392949 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082F01U / q11EdgeS004G024082Y) = N3.frac (20730591118987441392949) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082F01AtanArgument = N3.frac (20730591118987441392949) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20730591118987441392949 : Int) * 4825266453950000000000 = (20730591118987441392949 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082F01U / q11EdgeS004G024082Y) = q11EdgeS004G024082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082F01LogK : Int := 4
def q11EdgeS004G024082F01LogDown : Rat := ((449008737613 : Rat) / 549755813888)
def q11EdgeS004G024082F01LogUp : Rat := ((898017475227 : Rat) / 1099511627776)
def q11EdgeS004G024082F01LogY : Rat := ((-100747076275 : Rat) / 998764551501)
theorem q11EdgeS004G024082F01LogK_exact : logRed q11EdgeS004G024082F01LogArgument = q11EdgeS004G024082F01LogK := by
  have hBridge1 : q11EdgeS004G024082F01LogArgument = N3.frac (453040604494256184936005714958473061426916601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10245500488021934995535880616599841682643401 : Int) * 453040604494256184936005714958473061426916601 + (-133886911217856024877387017003973041857363298 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082F01LogArgument.num = (453040604494256184936005714958473061426916601 : Int) ∧ q11EdgeS004G024082F01LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (10245500488021934995535880616599841682643401) (-133886911217856024877387017003973041857363298) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 453040604494256184936005714958473061426916601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (453040604494256184936005714958473061426916601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 453040604494256184936005714958473061426916601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554692337551886600659093102467587040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453040604494256184936005714958473061426916601 : Int) * 1 * (554692337551886600659093102467587040400000000 : Int) = (453040604494256184936005714958473061426916601 : Int) * 34668271096992912541193318904224190025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082F01LogArgument / pow2z (4 : Int)) = N3.frac (453040604494256184936005714958473061426916601) (554692337551886600659093102467587040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (554692337551886600659093102467587040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554692337551886600659093102467587040399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (453040604494256184936005714958473061426916601 : Int) * 3 ≤ (4 : Int) * 554692337551886600659093102467587040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 859647536724777847828355264994928977319250197 rfl
  have hBridge42 : (q11EdgeS004G024082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (554692337551886600659093102467587040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554692337551886600659093102467587040399999999 rfl
  have hInt45 : (2 : Int) * 554692337551886600659093102467587040400000000 ≤ (453040604494256184936005714958473061426916601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249737138378995353489830939940245103480749803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G024082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 453040604494256184936005714958473061426916601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G024082F01LogDown_exact : rdn (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK) = q11EdgeS004G024082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogArgument = N3.frac (453040604494256184936005714958473061426916601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (554692337551886600659093102467587040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453040604494256184936005714958473061426916601 : Int) * 1 * (554692337551886600659093102467587040400000000 : Int) = (453040604494256184936005714958473061426916601 : Int) * 34668271096992912541193318904224190025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK) = N3.frac (453040604494256184936005714958473061426916601) (554692337551886600659093102467587040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (554692337551886600659093102467587040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898017475226 : Int) * 554692337551886600659093102467587040400000000 ≤ (453040604494256184936005714958473061426916601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549284244404838628815563492549448095707109376 rfl
  have hInt18 : (453040604494256184936005714958473061426916601 : Int) * 1099511627776 < ((898017475226 : Int)+1) * 554692337551886600659093102467587040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5408093147047971843529609918138944692890623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK)) = N3.frac (898017475226) 1099511627776 := root129_rdn_cert (898017475226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F01LogDown = N3.frac (449008737613) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898017475226 : Int) * 549755813888 = (449008737613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK)) = q11EdgeS004G024082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F01LogUp_exact : rup (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK) = q11EdgeS004G024082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogArgument = N3.frac (453040604494256184936005714958473061426916601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (554692337551886600659093102467587040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453040604494256184936005714958473061426916601 : Int) * 1 * (554692337551886600659093102467587040400000000 : Int) = (453040604494256184936005714958473061426916601 : Int) * 34668271096992912541193318904224190025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK) = N3.frac (453040604494256184936005714958473061426916601) (554692337551886600659093102467587040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (554692337551886600659093102467587040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898017475227 : Int)-1) * 554692337551886600659093102467587040400000000 < (453040604494256184936005714958473061426916601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549284244404838628815563492549448095707109375 rfl
  have hInt18 : (453040604494256184936005714958473061426916601 : Int) * 1099511627776 ≤ (898017475227 : Int) * 554692337551886600659093102467587040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5408093147047971843529609918138944692890624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK)) = N3.frac (898017475227) 1099511627776 := root129_rup_cert (898017475227 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F01LogUp = N3.frac (898017475227) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898017475227 : Int) * 1099511627776 = (898017475227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082F01LogArgument / pow2z q11EdgeS004G024082F01LogK)) = q11EdgeS004G024082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F01LogY_exact : logCoordinate q11EdgeS004G024082F01LogDown = q11EdgeS004G024082F01LogY := by
  have hBridge1 : q11EdgeS004G024082F01LogDown = N3.frac (449008737613) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449008737613 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100747076275 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082F01LogDown - (1 : Rat)) = N3.frac (-100747076275) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449008737613 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (998764551501 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082F01LogDown + (1 : Rat)) = N3.frac (998764551501) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100747076275 : Int) * 549755813888 * (998764551501 : Int) = (-100747076275 : Int) * 549755813888 * (998764551501 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082F01LogDown - (1 : Rat)) / (q11EdgeS004G024082F01LogDown + (1 : Rat))) = N3.frac (-100747076275) (998764551501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082F01LogDown = ((q11EdgeS004G024082F01LogDown - (1 : Rat)) / (q11EdgeS004G024082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082F01LogDown = N3.frac (-100747076275) (998764551501) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt23 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100747076275 : Int) * 998764551501 = (-100747076275 : Int) * 998764551501 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082F01LogDown = q11EdgeS004G024082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082F01LogH0 : Rat := ((8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828 : Rat) / 8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453)
def q11EdgeS004G024082F01LogH1 : Rat := ((2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151 : Rat) / 8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453)
def q11EdgeS004G024082F01LogH2 : Rat := ((8554545607537101299845876097964899638493808858487937919186038946288543328 : Rat) / 42461657114873458869197218131850733177069779767677765851196699511150857265)
def q11EdgeS004G024082F01LogH3 : Rat := ((1225898477674817246469582158119246374546304559279 : Rat) / 8513354049725897649665337382610048409127091262453)
def q11EdgeS004G024082F01LogH4 : Rat := ((136594897322056500071156 : Rat) / 1219204102520547832764779)
def q11EdgeS004G024082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F01LogP1 : Rat := ((10149973377960667875625 : Rat) / 997530629334993681353001)
def q11EdgeS004G024082F01LogP2 : Rat := ((103021959573310290853388677238507850469140625 : Rat) / 995067356461468556454390083681693969897971706001)
def q11EdgeS004G024082F01LogP3 : Rat := ((1045670147014439618968038312767176330362420431974215108838134765625 : Rat) / 992610166321717220318896008277030126217215630932726993924078689871059001)
def q11EdgeS004G024082F01LogP4 : Rat := ((10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625 : Rat) / 990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001)
def q11EdgeS004G024082F01LogP5 : Rat := ((107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625 : Rat) / 987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001)
def q11EdgeS004G024082F01LogP6 : Rat := ((1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625 : Rat) / 985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001)
theorem q11EdgeS004G024082F01LogH6_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 6 0 = q11EdgeS004G024082F01LogH6 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082F01LogH5_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 5 1 = q11EdgeS004G024082F01LogH5 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10149973377960667875625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 997530629334993681353001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH6)) = q11EdgeS004G024082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 5 0 q11EdgeS004G024082F01LogH6 q11EdgeS004G024082F01LogH5 q11EdgeS004G024082F01LogH6_exact hBridge32
theorem q11EdgeS004G024082F01LogH4_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 4 2 = q11EdgeS004G024082F01LogH4 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH4 = N3.frac (136594897322056500071156) (1219204102520547832764779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10972836922684930494883011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10149973377960667875625 : Int) * (1 : Int) * (10972836922684930494883011 : Int) = (10149973377960667875625 : Int) * 997530629334993681353001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH5) = N3.frac (10149973377960667875625) (10972836922684930494883011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10972836922684930494883011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1219204102520547832764779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10972836922684930494883011 + (10149973377960667875625 : Int) * 9) * (1219204102520547832764779 : Int) = (136594897322056500071156 : Int) * 9 * 10972836922684930494883011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH5)) = N3.frac (136594897322056500071156) (1219204102520547832764779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1219204102520547832764779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1219204102520547832764779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136594897322056500071156 : Int) * 1219204102520547832764779 = (136594897322056500071156 : Int) * 1219204102520547832764779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH5)) = q11EdgeS004G024082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 4 1 q11EdgeS004G024082F01LogH5 q11EdgeS004G024082F01LogH4 q11EdgeS004G024082F01LogH5_exact hBridge32
theorem q11EdgeS004G024082F01LogH3_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 3 3 = q11EdgeS004G024082F01LogH3 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH3 = N3.frac (1225898477674817246469582158119246374546304559279) (8513354049725897649665337382610048409127091262453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F01LogH4 = N3.frac (136594897322056500071156) (1219204102520547832764779) := rfl
  have hInt19 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1219204102520547832764779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1216193435675128235666476768944292629875298751779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10149973377960667875625 : Int) * (136594897322056500071156 : Int) * (1216193435675128235666476768944292629875298751779 : Int) = (1386434571384144400443627024993392095857972500 : Int) * 997530629334993681353001 * 1219204102520547832764779 := rfl
  have hBridge23 : ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH4) = N3.frac (1386434571384144400443627024993392095857972500) (1216193435675128235666476768944292629875298751779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1216193435675128235666476768944292629875298751779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8513354049725897649665337382610048409127091262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1216193435675128235666476768944292629875298751779 + (1386434571384144400443627024993392095857972500 : Int) * 7) * (8513354049725897649665337382610048409127091262453 : Int) = (1225898477674817246469582158119246374546304559279 : Int) * 7 * 1216193435675128235666476768944292629875298751779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH4)) = N3.frac (1225898477674817246469582158119246374546304559279) (8513354049725897649665337382610048409127091262453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8513354049725897649665337382610048409127091262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8513354049725897649665337382610048409127091262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1225898477674817246469582158119246374546304559279 : Int) * 8513354049725897649665337382610048409127091262453 = (1225898477674817246469582158119246374546304559279 : Int) * 8513354049725897649665337382610048409127091262453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH4)) = q11EdgeS004G024082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 3 2 q11EdgeS004G024082F01LogH4 q11EdgeS004G024082F01LogH3 q11EdgeS004G024082F01LogH4_exact hBridge32
theorem q11EdgeS004G024082F01LogH2_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 2 4 = q11EdgeS004G024082F01LogH2 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH2 = N3.frac (8554545607537101299845876097964899638493808858487937919186038946288543328) (42461657114873458869197218131850733177069779767677765851196699511150857265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F01LogH3 = N3.frac (1225898477674817246469582158119246374546304559279) (8513354049725897649665337382610048409127091262453) := rfl
  have hInt19 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8513354049725897649665337382610048409127091262453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8492331422974691773839443626370146635413955953535553170239339902230171453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10149973377960667875625 : Int) * (1225898477674817246469582158119246374546304559279 : Int) * (8492331422974691773839443626370146635413955953535553170239339902230171453 : Int) = (12442836912481905201286494318950600615970580990476949789339808811674375 : Int) * 997530629334993681353001 * 8513354049725897649665337382610048409127091262453 := rfl
  have hBridge23 : ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH3) = N3.frac (12442836912481905201286494318950600615970580990476949789339808811674375) (8492331422974691773839443626370146635413955953535553170239339902230171453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8492331422974691773839443626370146635413955953535553170239339902230171453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42461657114873458869197218131850733177069779767677765851196699511150857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8492331422974691773839443626370146635413955953535553170239339902230171453 + (12442836912481905201286494318950600615970580990476949789339808811674375 : Int) * 5) * (42461657114873458869197218131850733177069779767677765851196699511150857265 : Int) = (8554545607537101299845876097964899638493808858487937919186038946288543328 : Int) * 5 * 8492331422974691773839443626370146635413955953535553170239339902230171453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH3)) = N3.frac (8554545607537101299845876097964899638493808858487937919186038946288543328) (42461657114873458869197218131850733177069779767677765851196699511150857265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42461657114873458869197218131850733177069779767677765851196699511150857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42461657114873458869197218131850733177069779767677765851196699511150857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8554545607537101299845876097964899638493808858487937919186038946288543328 : Int) * 42461657114873458869197218131850733177069779767677765851196699511150857265 = (8554545607537101299845876097964899638493808858487937919186038946288543328 : Int) * 42461657114873458869197218131850733177069779767677765851196699511150857265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH3)) = q11EdgeS004G024082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 2 3 q11EdgeS004G024082F01LogH3 q11EdgeS004G024082F01LogH2 q11EdgeS004G024082F01LogH3_exact hBridge32
theorem q11EdgeS004G024082F01LogH1_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 1 5 = q11EdgeS004G024082F01LogH1 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH1 = N3.frac (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151) (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F01LogH2 = N3.frac (8554545607537101299845876097964899638493808858487937919186038946288543328) (42461657114873458869197218131850733177069779767677765851196699511150857265) := rfl
  have hInt19 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42461657114873458869197218131850733177069779767677765851196699511150857265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10149973377960667875625 : Int) * (8554545607537101299845876097964899638493808858487937919186038946288543328 : Int) * (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) = (17365682035410389177783515738335547828427597762901501637233097277085036540600101410637105516000 : Int) * 997530629334993681353001 * 42461657114873458869197218131850733177069779767677765851196699511150857265 := rfl
  have hBridge23 : ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH2) = N3.frac (17365682035410389177783515738335547828427597762901501637233097277085036540600101410637105516000) (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 + (17365682035410389177783515738335547828427597762901501637233097277085036540600101410637105516000 : Int) * 3) * (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) = (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151 : Int) * 3 * 8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH2)) = N3.frac (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151) (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151 : Int) * 8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 = (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151 : Int) * 8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH2)) = q11EdgeS004G024082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 1 4 q11EdgeS004G024082F01LogH2 q11EdgeS004G024082F01LogH1 q11EdgeS004G024082F01LogH2_exact hBridge32
theorem q11EdgeS004G024082F01LogH0_exact : hsum (q11EdgeS004G024082F01LogY ^ 2) 0 6 = q11EdgeS004G024082F01LogH0 := by
  have hBridge1 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt2 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge6 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge8 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F01LogH0 = N3.frac (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828) (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F01LogH1 = N3.frac (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151) (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453) := rfl
  have hInt19 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10149973377960667875625 : Int) * (2841152584995839290141532648212814632592940493485564609592664630490472157138885570120217520876151 : Int) * (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) = (28837623100431902468861565121660549325794567573018697750427761319068902474275806517171498905069230705874923069896719375 : Int) * 997530629334993681353001 * 8471360708881286702891247397423437254293538687167989323866294599640161361794856406128741246080453 := rfl
  have hBridge23 : ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH1) = N3.frac (28837623100431902468861565121660549325794567573018697750427761319068902474275806517171498905069230705874923069896719375) (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 + (28837623100431902468861565121660549325794567573018697750427761319068902474275806517171498905069230705874923069896719375 : Int) * 1) * (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) = (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828 : Int) * 1 * 8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH1)) = N3.frac (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828) (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828 : Int) * 8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 = (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828 : Int) * 8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F01LogY ^ 2) * q11EdgeS004G024082F01LogH1)) = q11EdgeS004G024082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 0 5 q11EdgeS004G024082F01LogH1 q11EdgeS004G024082F01LogH0 q11EdgeS004G024082F01LogH1_exact hBridge32
theorem q11EdgeS004G024082F01LogP0_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F01LogP0 := by
  have hBridge1 : q11EdgeS004G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082F01LogP1_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F01LogP1 := by
  have hBridge1 : q11EdgeS004G024082F01LogP1 = N3.frac (10149973377960667875625) (997530629334993681353001) := rfl
  have hBridge2 : q11EdgeS004G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt4 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge8 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge10 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10149973377960667875625 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 1 * 997530629334993681353001 := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogP0 * (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10149973377960667875625 : Int) * 997530629334993681353001 = (10149973377960667875625 : Int) * 997530629334993681353001 := rfl
  have hBridge19 : (q11EdgeS004G024082F01LogP0 * (q11EdgeS004G024082F01LogY ^ 2)) = q11EdgeS004G024082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 0 q11EdgeS004G024082F01LogP0 q11EdgeS004G024082F01LogP1 q11EdgeS004G024082F01LogP0_exact hBridge19
theorem q11EdgeS004G024082F01LogP2_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F01LogP2 := by
  have hBridge1 : q11EdgeS004G024082F01LogP2 = N3.frac (103021959573310290853388677238507850469140625) (995067356461468556454390083681693969897971706001) := rfl
  have hBridge2 : q11EdgeS004G024082F01LogP1 = N3.frac (10149973377960667875625) (997530629334993681353001) := rfl
  have hBridge3 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt4 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge8 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge10 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge9.trans hBridge8
  have hInt11 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995067356461468556454390083681693969897971706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10149973377960667875625 : Int) * (10149973377960667875625 : Int) * (995067356461468556454390083681693969897971706001 : Int) = (103021959573310290853388677238507850469140625 : Int) * 997530629334993681353001 * 997530629334993681353001 := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogP1 * (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (103021959573310290853388677238507850469140625) (995067356461468556454390083681693969897971706001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995067356461468556454390083681693969897971706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995067356461468556454390083681693969897971706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103021959573310290853388677238507850469140625 : Int) * 995067356461468556454390083681693969897971706001 = (103021959573310290853388677238507850469140625 : Int) * 995067356461468556454390083681693969897971706001 := rfl
  have hBridge19 : (q11EdgeS004G024082F01LogP1 * (q11EdgeS004G024082F01LogY ^ 2)) = q11EdgeS004G024082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 1 q11EdgeS004G024082F01LogP1 q11EdgeS004G024082F01LogP2 q11EdgeS004G024082F01LogP1_exact hBridge19
theorem q11EdgeS004G024082F01LogP3_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F01LogP3 := by
  have hBridge1 : q11EdgeS004G024082F01LogP3 = N3.frac (1045670147014439618968038312767176330362420431974215108838134765625) (992610166321717220318896008277030126217215630932726993924078689871059001) := rfl
  have hBridge2 : q11EdgeS004G024082F01LogP2 = N3.frac (103021959573310290853388677238507850469140625) (995067356461468556454390083681693969897971706001) := rfl
  have hBridge3 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt4 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge8 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge10 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge9.trans hBridge8
  have hInt11 : (995067356461468556454390083681693969897971706001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992610166321717220318896008277030126217215630932726993924078689871059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103021959573310290853388677238507850469140625 : Int) * (10149973377960667875625 : Int) * (992610166321717220318896008277030126217215630932726993924078689871059001 : Int) = (1045670147014439618968038312767176330362420431974215108838134765625 : Int) * 995067356461468556454390083681693969897971706001 * 997530629334993681353001 := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogP2 * (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (1045670147014439618968038312767176330362420431974215108838134765625) (992610166321717220318896008277030126217215630932726993924078689871059001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992610166321717220318896008277030126217215630932726993924078689871059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992610166321717220318896008277030126217215630932726993924078689871059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1045670147014439618968038312767176330362420431974215108838134765625 : Int) * 992610166321717220318896008277030126217215630932726993924078689871059001 = (1045670147014439618968038312767176330362420431974215108838134765625 : Int) * 992610166321717220318896008277030126217215630932726993924078689871059001 := rfl
  have hBridge19 : (q11EdgeS004G024082F01LogP2 * (q11EdgeS004G024082F01LogY ^ 2)) = q11EdgeS004G024082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 2 q11EdgeS004G024082F01LogP2 q11EdgeS004G024082F01LogP3 q11EdgeS004G024082F01LogP2_exact hBridge19
theorem q11EdgeS004G024082F01LogP4_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F01LogP4 := by
  have hBridge1 : q11EdgeS004G024082F01LogP4 = N3.frac (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625) (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001) := rfl
  have hBridge2 : q11EdgeS004G024082F01LogP3 = N3.frac (1045670147014439618968038312767176330362420431974215108838134765625) (992610166321717220318896008277030126217215630932726993924078689871059001) := rfl
  have hBridge3 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt4 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge8 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge10 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge9.trans hBridge8
  have hInt11 : (992610166321717220318896008277030126217215630932726993924078689871059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1045670147014439618968038312767176330362420431974215108838134765625 : Int) * (10149973377960667875625 : Int) * (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 : Int) = (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625 : Int) * 992610166321717220318896008277030126217215630932726993924078689871059001 * 997530629334993681353001 := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogP3 * (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625) (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625 : Int) * 990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 = (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625 : Int) * 990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 := rfl
  have hBridge19 : (q11EdgeS004G024082F01LogP3 * (q11EdgeS004G024082F01LogY ^ 2)) = q11EdgeS004G024082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 3 q11EdgeS004G024082F01LogP3 q11EdgeS004G024082F01LogP4 q11EdgeS004G024082F01LogP3_exact hBridge19
theorem q11EdgeS004G024082F01LogP5_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F01LogP5 := by
  have hBridge1 : q11EdgeS004G024082F01LogP5 = N3.frac (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625) (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001) := rfl
  have hBridge2 : q11EdgeS004G024082F01LogP4 = N3.frac (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625) (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001) := rfl
  have hBridge3 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt4 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge8 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge10 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge9.trans hBridge8
  have hInt11 : (990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10613524154324779885836456233456698773342776746338172527895989326816193852905426025390625 : Int) * (10149973377960667875625 : Int) * (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 : Int) = (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625 : Int) * 990159043895215328909366578919622536216127898500154596296060407750148730599398800716346379412001 * 997530629334993681353001 := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogP4 * (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625) (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625 : Int) * 987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 = (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625 : Int) * 987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 := rfl
  have hBridge19 : (q11EdgeS004G024082F01LogP4 * (q11EdgeS004G024082F01LogY ^ 2)) = q11EdgeS004G024082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 4 q11EdgeS004G024082F01LogP4 q11EdgeS004G024082F01LogP5 q11EdgeS004G024082F01LogP4_exact hBridge19
theorem q11EdgeS004G024082F01LogP6_exact : (q11EdgeS004G024082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F01LogP6 := by
  have hBridge1 : q11EdgeS004G024082F01LogP6 = N3.frac (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625) (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001) := rfl
  have hBridge2 : q11EdgeS004G024082F01LogP5 = N3.frac (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625) (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001) := rfl
  have hBridge3 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hInt4 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge8 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge10 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge9.trans hBridge8
  have hInt11 : (987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107726987612739026954854941094833427667710877131599882113820423192479095897011315050076609129238224029541015625 : Int) * (10149973377960667875625 : Int) * (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 : Int) = (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625 : Int) * 987713974198529780376828221434298540965246010798109542232640740345741652516058704257602847125998694240548818844496765001 * 997530629334993681353001 := rfl
  have hBridge15 : (q11EdgeS004G024082F01LogP5 * (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625) (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625 : Int) * 985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 = (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625 : Int) * 985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 := rfl
  have hBridge19 : (q11EdgeS004G024082F01LogP5 * (q11EdgeS004G024082F01LogY ^ 2)) = q11EdgeS004G024082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01LogY ^ 2) 5 q11EdgeS004G024082F01LogP5 q11EdgeS004G024082F01LogP6 q11EdgeS004G024082F01LogP5_exact hBridge19
def q11EdgeS004G024082F01LogPositive : QI := ⟨((2825917358345 : Rat) / 1099511627776), ((706479339587 : Rat) / 274877906944)⟩
theorem q11EdgeS004G024082F01LogPositive_exact : logPos q11EdgeS004G024082F01LogArgument q11EdgeS004G024082F01LogK = q11EdgeS004G024082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082F01LogArgument q11EdgeS004G024082F01LogK q11EdgeS004G024082F01LogDown q11EdgeS004G024082F01LogUp q11EdgeS004G024082F01LogY q11EdgeS004G024082F01LogH0 q11EdgeS004G024082F01LogP6 q11EdgeS004G024082F01LogPositive
    q11EdgeS004G024082F01LogDown_exact q11EdgeS004G024082F01LogUp_exact q11EdgeS004G024082F01LogY_exact q11EdgeS004G024082F01LogH0_exact q11EdgeS004G024082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F01LogDown = N3.frac (449008737613) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082F01LogUp = N3.frac (898017475227) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082F01LogY = N3.frac (-100747076275) (998764551501) := rfl
  have hBridge7 : q11EdgeS004G024082F01LogH0 = N3.frac (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828) (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453) := rfl
  have hBridge8 : q11EdgeS004G024082F01LogP6 = N3.frac (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625) (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449008737613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449008737612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (998764551501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998764551500 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100747076275 : Int) * 1 < (0 : Int) * 998764551501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100747076274 rfl
  have hBridge16 : q11EdgeS004G024082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082F01LogY) = N3.frac (100747076275) (998764551501) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100747076275) (998764551501))
  have hInt18 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100747076275 : Int) * (8479279402354520023470614126281770288695121548845733670185242984277080818445000276276662524316391392541681484295035708828 : Int) * (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) = (-854262608706047243395608751601601993417196180901957268278488368316371686950217869726440992339737525857150250615027177161143206855700 : Int) * 998764551501 * 8450441779254088121001752561160109739369326981272714972434815222958011915970724469759491025411322161835806561225138989453 := rfl
  have hBridge22 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0) = N3.frac (-854262608706047243395608751601601993417196180901957268278488368316371686950217869726440992339737525857150250615027177161143206855700) (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-854262608706047243395608751601601993417196180901957268278488368316371686950217869726440992339737525857150250615027177161143206855700 : Int) * (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) = (-1708525217412094486791217503203203986834392361803914536556976736632743373900435739452881984679475051714300501230054354322286413711400 : Int) * 1 * 8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) = N3.frac (-1708525217412094486791217503203203986834392361803914536556976736632743373900435739452881984679475051714300501230054354322286413711400) (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (984057685836678527556070049312712744598708987018043609766890393588452975260231889567659562863647343522715993206229391606826298330516833250019844861564669501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100747076275 : Int) * (1093426056357199765978073724221712632118528746039833835612335231470320470384752155158639518287947812776291735876298010349273681640625 : Int) * (984057685836678527556070049312712744598708987018043609766890393588452975260231889567659562863647343522715993206229391606826298330516833250019844861564669501 : Int) = (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * 998764551501 * 985274942285227123035097849274917569748603627176584877161325452499594094582493094693176112156954308375409976590317524530440827130203161223118001 := rfl
  have hBridge32 : ((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) = N3.frac (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875) (984057685836678527556070049312712744598708987018043609766890393588452975260231889567659562863647343522715993206229391606826298330516833250019844861564669501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (998764551501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100747076275 : Int) * (-100747076275 : Int) * (997530629334993681353001 : Int) = (10149973377960667875625 : Int) * 998764551501 * 998764551501 := rfl
  have hBridge37 : (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) = N3.frac (10149973377960667875625) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082F01LogY ^ 2) = (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogY) := pow_two q11EdgeS004G024082F01LogY
  have hBridge39 : (q11EdgeS004G024082F01LogY ^ 2) = N3.frac (10149973377960667875625) (997530629334993681353001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 997530629334993681353001 - (10149973377960667875625 : Int) * 1) * (997530629334993681353001 : Int) = (987380655957033013477376 : Int) * 1 * 997530629334993681353001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2)) = N3.frac (987380655957033013477376) (997530629334993681353001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (984057685836678527556070049312712744598708987018043609766890393588452975260231889567659562863647343522715993206229391606826298330516833250019844861564669501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (997530629334993681353001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (974044800998968329808749889209804036309524276001789480845914253138530875551298808108840383493621655788948189645857090434301556559575272082398764106698981376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (987380655957033013477376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * 997530629334993681353001 * (974044800998968329808749889209804036309524276001789480845914253138530875551298808108840383493621655788948189645857090434301556559575272082398764106698981376 : Int) = (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * 984057685836678527556070049312712744598708987018043609766890393588452975260231889567659562863647343522715993206229391606826298330516833250019844861564669501 * (987380655957033013477376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))) = N3.frac (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875) (974044800998968329808749889209804036309524276001789480845914253138530875551298808108840383493621655788948189645857090434301556559575272082398764106698981376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (974044800998968329808749889209804036309524276001789480845914253138530875551298808108840383493621655788948189645857090434301556559575272082398764106698981376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * (487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 : Int) = (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * 1 * 974044800998968329808749889209804036309524276001789480845914253138530875551298808108840383493621655788948189645857090434301556559575272082398764106698981376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2)))) = N3.frac (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875) (487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G024082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G024082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((898017475227 : Int) * 549755813888 - (449008737613 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G024082F01LogUp - q11EdgeS004G024082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898017475226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449008737613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (898017475226 : Int) = (1 : Int) * 1099511627776 * (449008737613 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082F01LogUp - q11EdgeS004G024082F01LogDown) / q11EdgeS004G024082F01LogDown) = N3.frac (1) (898017475226) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1708525217412094486791217503203203986834392361803914536556976736632743373900435739452881984679475051714300501230054354322286413711400 : Int) * 487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 - (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * 8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953) * (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) = (-7591341374502170615032209991886282104232562214597200132227597356430583758077070400433884235025801650228570085855231682197023844783173214060759095439472523175 : Int) * 8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 * 487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) = N3.frac (-7591341374502170615032209991886282104232562214597200132227597356430583758077070400433884235025801650228570085855231682197023844783173214060759095439472523175) (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7591341374502170615032209991886282104232562214597200132227597356430583758077070400433884235025801650228570085855231682197023844783173214060759095439472523175 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976) * (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 : Int) = (45958874410834334233953087487846892125633607126996391030791130004554456766188923021405800503968024287209200183286102279348348537338116747498753042123068948323933915613035309 : Int) * 37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogK : Rat) * L2.lo)) = N3.frac (45958874410834334233953087487846892125633607126996391030791130004554456766188923021405800503968024287209200183286102279348348537338116747498753042123068948323933915613035309) (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1708525217412094486791217503203203986834392361803914536556976736632743373900435739452881984679475051714300501230054354322286413711400 : Int) * 487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 + (110159478300891253468405143471738197559176430418055243624761748895810156828546503972738090274185135706992483025981549613289014995098114013671875 : Int) * 8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953) * (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) = (-7591341374485206055373872738852147712137914532173086961943216848912370448747115636282288073413999984326345574956354839811022686142726705751513985881367054425 : Int) * 8440001693642021768493047215582055076093147865047061395612465804115466089809114324085384091332973773013361078924619039887413914318953 * 487022400499484164904374944604902018154762138000894740422957126569265437775649404054420191746810827894474094822928545217150778279787636041199382053349490688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) = N3.frac (-7591341374485206055373872738852147712137914532173086961943216848912370448747115636282288073413999984326345574956354839811022686142726705751513985881367054425) (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898017475226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7591341374485206055373872738852147712137914532173086961943216848912370448747115636282288073413999984326345574956354839811022686142726705751513985881367054425 : Int) * 898017475226 + (1 : Int) * 37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976) * (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) = (-7591341374443446595371134325841846337552470808217039889460576957487661722133695038321104802483817990335322958045805973398839054446063888400328418747715881049 : Int) * 37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 * 898017475226 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogUp - q11EdgeS004G024082F01LogDown) / q11EdgeS004G024082F01LogDown)) = N3.frac (-7591341374443446595371134325841846337552470808217039889460576957487661722133695038321104802483817990335322958045805973398839054446063888400328418747715881049) (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7591341374443446595371134325841846337552470808217039889460576957487661722133695038321104802483817990335322958045805973398839054446063888400328418747715881049 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976) * (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 : Int) = (45958874410862336028678066204410248949302391692597010377580817703608792177257670616761842024743286965518644871543054299893203088435305371683987644289212000437795671781606611 : Int) * 37500724838460280697636870734577455397916684626068895012567698745833438708725004112190354764504433747874505301365497981720609927543647975172352418107910782976 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogUp - q11EdgeS004G024082F01LogDown) / q11EdgeS004G024082F01LogDown)) + ((q11EdgeS004G024082F01LogK : Rat) * L2.hi)) = N3.frac (45958874410862336028678066204410248949302391692597010377580817703608792177257670616761842024743286965518644871543054299893203088435305371683987644289212000437795671781606611) (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2825917358345 : Int) * 17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 ≤ (45958874410834334233953087487846892125633607126996391030791130004554456766188923021405800503968024287209200183286102279348348537338116747498753042123068948323933915613035309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13386567392243522276923232210339929380628357732200018891211443043167144755146043441094244855151832041267608542705053796911723317793548082578431027673646495541873522753142784 rfl
  have hInt115 : (45958874410834334233953087487846892125633607126996391030791130004554456766188923021405800503968024287209200183286102279348348537338116747498753042123068948323933915613035309 : Int) * 1099511627776 < ((2825917358345 : Int)+1) * 17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4495171670285221799632435063456846150147038913378792283451957008824050307836994561010683526054887237008122210891012669286535047619949830387511554508241504458126477246857215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogK : Rat) * L2.lo))) = N3.frac (2825917358345) 1099511627776 := root129_rdn_cert (2825917358345 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2825917358348 : Int)-1) * 17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 < (45958874410862336028678066204410248949302391692597010377580817703608792177257670616761842024743286965518644871543054299893203088435305371683987644289212000437795671781606611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8411388165896793019343691489528700322079597543529758459800986633261511040786958220335976994737370504754335293118142762546837542183771428782268688694807713881714837092827135 rfl
  have hInt119 : (45958874410862336028678066204410248949302391692597010377580817703608792177257670616761842024743286965518644871543054299893203088435305371683987644289212000437795671781606611 : Int) * 1099511627776 ≤ (2825917358348 : Int) * 17881739062528744076555667273796775530775396645578811174663400051991195062983038002104928381206719278275730753596066466198258365413497912965942582181888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9470350896631951057211975784268075208695799102049052714862413418729684022196079781768951386469348773521395460477923703651420823229726484183673893487080286118285162907172864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogUp - q11EdgeS004G024082F01LogDown) / q11EdgeS004G024082F01LogDown)) + ((q11EdgeS004G024082F01LogK : Rat) * L2.hi))) = N3.frac (2825917358348) 1099511627776 := root129_rup_cert (2825917358348 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082F01LogPositive.lo = N3.frac (2825917358345) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082F01LogPositive.hi = N3.frac (706479339587) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2825917358345 : Int) * 1099511627776 = (2825917358345 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogK : Rat) * L2.lo))) = q11EdgeS004G024082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2825917358348 : Int) * 274877906944 = (706479339587 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082F01LogY * q11EdgeS004G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F01LogY) * q11EdgeS004G024082F01LogP6) / ((1 : Rat) - (q11EdgeS004G024082F01LogY ^ 2))))) + ((q11EdgeS004G024082F01LogUp - q11EdgeS004G024082F01LogDown) / q11EdgeS004G024082F01LogDown)) + ((q11EdgeS004G024082F01LogK : Rat) * L2.hi))) = q11EdgeS004G024082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082F01LogValue : QI := ⟨((2825917358345 : Rat) / 1099511627776), ((706479339587 : Rat) / 274877906944)⟩
theorem q11EdgeS004G024082F01LogValue_exact : logI q11EdgeS004G024082F01LogArgument = q11EdgeS004G024082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082F01LogArgument q11EdgeS004G024082F01LogK q11EdgeS004G024082F01LogPositive q11EdgeS004G024082F01LogValue q11EdgeS004G024082F01LogK_exact q11EdgeS004G024082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F01LogArgument = N3.frac (453040604494256184936005714958473061426916601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (453040604494256184936005714958473061426916601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453040604494256184936005714958473061426916600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F01LogPositive.lo = N3.frac (2825917358345) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082F01LogPositive.hi = N3.frac (706479339587) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G024082F01LogValue.lo = N3.frac (2825917358345) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082F01LogValue.hi = N3.frac (706479339587) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2825917358345 : Int) * 1099511627776 = (2825917358345 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082F01LogPositive.lo = q11EdgeS004G024082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706479339587 : Int) * 274877906944 = (706479339587 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G024082F01LogPositive.hi = q11EdgeS004G024082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082F01AtanMagnitude : Rat := ((20730591118987441392949 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082F01AtanReduced : Rat := ((4825266453950000000000 : Rat) / 20730591118987441392949)
def q11EdgeS004G024082F01AtanRatio : Rat := ((-1429525303187441392949 : Rat) / 87747630929899765571796)
def q11EdgeS004G024082F01AtanDown : Rat := ((-17912502895 : Rat) / 1099511627776)
def q11EdgeS004G024082F01AtanUp : Rat := ((-8956251447 : Rat) / 549755813888)
def q11EdgeS004G024082F01AtanIndex : Nat := 1
theorem q11EdgeS004G024082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082F01AtanArgument = q11EdgeS004G024082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082F01AtanArgument = N3.frac (20730591118987441392949) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (20730591118987441392949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20730591118987441392949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082F01AtanMagnitude = N3.frac (20730591118987441392949) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20730591118987441392949 : Int) * 4825266453950000000000 = (20730591118987441392949 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082F01AtanArgument = q11EdgeS004G024082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082F01AtanMagnitude = q11EdgeS004G024082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G024082F01AtanMagnitude = N3.frac (20730591118987441392949) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (20730591118987441392949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15905324665037441392948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (20730591118987441392949 : Int) = (4825266453950000000000 : Int) * 1 * (20730591118987441392949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082F01AtanMagnitude) = N3.frac (4825266453950000000000) (20730591118987441392949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082F01AtanReduced = N3.frac (4825266453950000000000) (20730591118987441392949) := rfl
  have hInt14 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 20730591118987441392949 = (4825266453950000000000 : Int) * 20730591118987441392949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082F01AtanMagnitude) = q11EdgeS004G024082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082F01AtanIndex_exact : atIdx q11EdgeS004G024082F01AtanReduced = q11EdgeS004G024082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G024082F01AtanReduced = N3.frac (4825266453950000000000) (20730591118987441392949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20730591118987441392949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20730591118987441392948 rfl
  have hInt12 : (1 : Int) * 20730591118987441392949 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17871540512612558607051 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20730591118987441392949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20730591118987441392948 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4825266453950000000000 : Int) * 8 < (3 : Int) * 20730591118987441392949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23589641725362324178846 rfl
  have hBridge25 : q11EdgeS004G024082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G024082F01AtanIndex]
theorem q11EdgeS004G024082F01AtanRatio_exact : (q11EdgeS004G024082F01AtanReduced - (q11EdgeS004G024082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082F01AtanReduced * ((q11EdgeS004G024082F01AtanIndex : Rat) / 4)) = q11EdgeS004G024082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G024082F01AtanReduced = N3.frac (4825266453950000000000) (20730591118987441392949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G024082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G024082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82922364475949765571796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 4 - (1 : Int) * 20730591118987441392949) * (82922364475949765571796 : Int) = (-1429525303187441392949 : Int) * 20730591118987441392949 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082F01AtanReduced - ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1429525303187441392949) (82922364475949765571796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (20730591118987441392949 : Int) = (1206316613487500000000 : Int) * 20730591118987441392949 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082F01AtanReduced * ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206316613487500000000) (20730591118987441392949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20730591118987441392949 + (1206316613487500000000 : Int) * 1) * (20730591118987441392949 : Int) = (21936907732474941392949 : Int) * 1 * 20730591118987441392949 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082F01AtanReduced * ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21936907732474941392949) (20730591118987441392949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (82922364475949765571796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20730591118987441392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87747630929899765571796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21936907732474941392949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1429525303187441392949 : Int) * 20730591118987441392949 * (87747630929899765571796 : Int) = (-1429525303187441392949 : Int) * 82922364475949765571796 * (21936907732474941392949 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082F01AtanReduced - ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F01AtanReduced * ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1429525303187441392949) (87747630929899765571796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082F01AtanRatio = N3.frac (-1429525303187441392949) (87747630929899765571796) := rfl
  have hInt35 : (87747630929899765571796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (87747630929899765571796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1429525303187441392949 : Int) * 87747630929899765571796 = (-1429525303187441392949 : Int) * 87747630929899765571796 := rfl
  have hBridge38 : ((q11EdgeS004G024082F01AtanReduced - ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F01AtanReduced * ((q11EdgeS004G024082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082F01AtanDown_exact : rdn q11EdgeS004G024082F01AtanRatio = q11EdgeS004G024082F01AtanDown := by
  have hBridge1 : q11EdgeS004G024082F01AtanRatio = N3.frac (-1429525303187441392949) (87747630929899765571796) := rfl
  have hInt2 : 0 < (87747630929899765571796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-17912502895 : Int) * 87747630929899765571796 ≤ (-1429525303187441392949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6617485662661341397996 rfl
  have hInt4 : (-1429525303187441392949 : Int) * 1099511627776 < ((-17912502895 : Int)+1) * 87747630929899765571796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81130145267238424173799 rfl
  have hBridge5 : (rdn q11EdgeS004G024082F01AtanRatio) = N3.frac (-17912502895) 1099511627776 := root129_rdn_cert (-17912502895 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17912502895 : Int) * 1099511627776 = (-17912502895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082F01AtanRatio) = q11EdgeS004G024082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082F01AtanUp_exact : rup q11EdgeS004G024082F01AtanRatio = q11EdgeS004G024082F01AtanUp := by
  have hBridge1 : q11EdgeS004G024082F01AtanRatio = N3.frac (-1429525303187441392949) (87747630929899765571796) := rfl
  have hInt2 : 0 < (87747630929899765571796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-17912502894 : Int)-1) * 87747630929899765571796 < (-1429525303187441392949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6617485662661341397995 rfl
  have hInt4 : (-1429525303187441392949 : Int) * 1099511627776 ≤ (-17912502894 : Int) * 87747630929899765571796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81130145267238424173800 rfl
  have hBridge5 : (rup q11EdgeS004G024082F01AtanRatio) = N3.frac (-17912502894) 1099511627776 := root129_rup_cert (-17912502894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F01AtanUp = N3.frac (-8956251447) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-17912502894 : Int) * 549755813888 = (-8956251447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082F01AtanRatio) = q11EdgeS004G024082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082F01AtanH0 : Rat := ((255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS004G024082F01AtanH1 : Rat := ((70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713 : Rat) / (99 * 2 ^ 320))
def q11EdgeS004G024082F01AtanH2 : Rat := ((174884705913928198195725874430248561342286689150318691989409664334053715699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G024082F01AtanH3 : Rat := ((144658800802846477576816761998748589267109304243199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G024082F01AtanH4 : Rat := ((13295296295921250471338711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F01AtanP1 : Rat := ((320857759963383381025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082F01AtanP2 : Rat := ((102949702128720147315156784785160330050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082F01AtanP3 : Rat := ((33032210813918708117974127976323659510039931060251021914390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082F01AtanP4 : Rat := ((10598641168392205631551858478656444432377178528989800586493808265206383415062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082F01AtanP5 : Rat := ((3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082F01AtanP6 : Rat := ((1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082F01AtanH6_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 6 0 = q11EdgeS004G024082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082F01AtanH5_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 5 1 = q11EdgeS004G024082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-320857759963383381025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH6)) = q11EdgeS004G024082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F01AtanDown ^ 2) 5 0 q11EdgeS004G024082F01AtanH6 q11EdgeS004G024082F01AtanH5 q11EdgeS004G024082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59d450ba825b152c : q11EdgeS004G024082F01AtanH4 = N3.frac (13295296295921250471338711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanH4_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 4 2 = q11EdgeS004G024082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH4 = N3.frac (13295296295921250471338711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59d450ba825b152c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-320857759963383381025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-320857759963383381025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH5) = N3.frac (-320857759963383381025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-320857759963383381025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295296295921250471338711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH5)) = N3.frac (13295296295921250471338711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295296295921250471338711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295296295921250471338711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH5)) = q11EdgeS004G024082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F01AtanDown ^ 2) 4 1 q11EdgeS004G024082F01AtanH5 q11EdgeS004G024082F01AtanH4 q11EdgeS004G024082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_61668e5044eae5a9 : q11EdgeS004G024082F01AtanH3 = N3.frac (144658800802846477576816761998748589267109304243199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanH3_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 3 3 = q11EdgeS004G024082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH3 = N3.frac (144658800802846477576816761998748589267109304243199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61668e5044eae5a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F01AtanH4 = N3.frac (13295296295921250471338711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59d450ba825b152c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-320857759963383381025 : Int) * (13295296295921250471338711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4265898987558760764005205737632811261145358775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH4) = N3.frac (-4265898987558760764005205737632811261145358775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4265898987558760764005205737632811261145358775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144658800802846477576816761998748589267109304243199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH4)) = N3.frac (144658800802846477576816761998748589267109304243199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144658800802846477576816761998748589267109304243199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144658800802846477576816761998748589267109304243199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH4)) = q11EdgeS004G024082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F01AtanDown ^ 2) 3 2 q11EdgeS004G024082F01AtanH4 q11EdgeS004G024082F01AtanH3 q11EdgeS004G024082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4006506800c1acae : q11EdgeS004G024082F01AtanH2 = N3.frac (174884705913928198195725874430248561342286689150318691989409664334053715699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanH2_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 2 4 = q11EdgeS004G024082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH2 = N3.frac (174884705913928198195725874430248561342286689150318691989409664334053715699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4006506800c1acae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F01AtanH3 = N3.frac (144658800802846477576816761998748589267109304243199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61668e5044eae5a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-320857759963383381025 : Int) * (144658800802846477576816761998748589267109304243199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-6630699826370086604115628660074344926843328073516972925869918783128425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH3) = N3.frac (-6630699826370086604115628660074344926843328073516972925869918783128425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-6630699826370086604115628660074344926843328073516972925869918783128425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174884705913928198195725874430248561342286689150318691989409664334053715699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH3)) = N3.frac (174884705913928198195725874430248561342286689150318691989409664334053715699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174884705913928198195725874430248561342286689150318691989409664334053715699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174884705913928198195725874430248561342286689150318691989409664334053715699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH3)) = q11EdgeS004G024082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F01AtanDown ^ 2) 2 3 q11EdgeS004G024082F01AtanH3 q11EdgeS004G024082F01AtanH2 q11EdgeS004G024082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bca6838c37512916 : q11EdgeS004G024082F01AtanH1 = N3.frac (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanH1_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 1 5 = q11EdgeS004G024082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH1 = N3.frac (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bca6838c37512916
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F01AtanH2 = N3.frac (174884705913928198195725874430248561342286689150318691989409664334053715699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4006506800c1acae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-320857759963383381025 : Int) * (174884705913928198195725874430248561342286689150318691989409664334053715699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-11222622998279613566582281532977930563589518714675026509204088515235953704951056443013348242295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH2) = N3.frac (-11222622998279613566582281532977930563589518714675026509204088515235953704951056443013348242295) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-11222622998279613566582281532977930563589518714675026509204088515235953704951056443013348242295 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH2)) = N3.frac (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH2)) = q11EdgeS004G024082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F01AtanDown ^ 2) 1 4 q11EdgeS004G024082F01AtanH2 q11EdgeS004G024082F01AtanH1 q11EdgeS004G024082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e93d0bd72ebd763 : q11EdgeS004G024082F01AtanH0 = N3.frac (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanH0_exact : hsum (-q11EdgeS004G024082F01AtanDown ^ 2) 0 6 = q11EdgeS004G024082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge8 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (-320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F01AtanH0 = N3.frac (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e93d0bd72ebd763
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F01AtanH1 = N3.frac (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bca6838c37512916
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-320857759963383381025 : Int) * (70476349562391753105469134022062241851325659719054866381743168969618014997056187094314735520664713 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-22612883650985392505218863278313445231885541854373883463772280501473317833132308578779692624654078464934801965351270825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH1) = N3.frac (-22612883650985392505218863278313445231885541854373883463772280501473317833132308578779692624654078464934801965351270825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-22612883650985392505218863278313445231885541854373883463772280501473317833132308578779692624654078464934801965351270825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH1)) = N3.frac (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F01AtanDown ^ 2)) * q11EdgeS004G024082F01AtanH1)) = q11EdgeS004G024082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F01AtanDown ^ 2) 0 5 q11EdgeS004G024082F01AtanH1 q11EdgeS004G024082F01AtanH0 q11EdgeS004G024082F01AtanH1_exact hBridge33
theorem q11EdgeS004G024082F01AtanP0_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e60a8d7bb98a63d : q11EdgeS004G024082F01AtanP1 = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanP1_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP1 = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e60a8d7bb98a63d
  have hBridge2 : q11EdgeS004G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge10 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (320857759963383381025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01AtanP0 * (q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320857759963383381025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (320857759963383381025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F01AtanP0 * (q11EdgeS004G024082F01AtanDown ^ 2)) = q11EdgeS004G024082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01AtanDown ^ 2) 0 q11EdgeS004G024082F01AtanP0 q11EdgeS004G024082F01AtanP1 q11EdgeS004G024082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ad169a27c59a4ff : q11EdgeS004G024082F01AtanP2 = N3.frac (102949702128720147315156784785160330050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanP2_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP2 = N3.frac (102949702128720147315156784785160330050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ad169a27c59a4ff
  have hBridge2 : q11EdgeS004G024082F01AtanP1 = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e60a8d7bb98a63d
  have hBridge3 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge10 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320857759963383381025 : Int) * (320857759963383381025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (102949702128720147315156784785160330050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01AtanP1 * (q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (102949702128720147315156784785160330050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102949702128720147315156784785160330050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (102949702128720147315156784785160330050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F01AtanP1 * (q11EdgeS004G024082F01AtanDown ^ 2)) = q11EdgeS004G024082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01AtanDown ^ 2) 1 q11EdgeS004G024082F01AtanP1 q11EdgeS004G024082F01AtanP2 q11EdgeS004G024082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f7296012fde4da8f : q11EdgeS004G024082F01AtanP3 = N3.frac (33032210813918708117974127976323659510039931060251021914390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanP3_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP3 = N3.frac (33032210813918708117974127976323659510039931060251021914390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7296012fde4da8f
  have hBridge2 : q11EdgeS004G024082F01AtanP2 = N3.frac (102949702128720147315156784785160330050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ad169a27c59a4ff
  have hBridge3 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge10 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102949702128720147315156784785160330050625 : Int) * (320857759963383381025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (33032210813918708117974127976323659510039931060251021914390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01AtanP2 * (q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (33032210813918708117974127976323659510039931060251021914390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33032210813918708117974127976323659510039931060251021914390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (33032210813918708117974127976323659510039931060251021914390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F01AtanP2 * (q11EdgeS004G024082F01AtanDown ^ 2)) = q11EdgeS004G024082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01AtanDown ^ 2) 2 q11EdgeS004G024082F01AtanP2 q11EdgeS004G024082F01AtanP3 q11EdgeS004G024082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a578dbcf61ae4c8 : q11EdgeS004G024082F01AtanP4 = N3.frac (10598641168392205631551858478656444432377178528989800586493808265206383415062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanP4_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP4 = N3.frac (10598641168392205631551858478656444432377178528989800586493808265206383415062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a578dbcf61ae4c8
  have hBridge2 : q11EdgeS004G024082F01AtanP3 = N3.frac (33032210813918708117974127976323659510039931060251021914390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7296012fde4da8f
  have hBridge3 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge10 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33032210813918708117974127976323659510039931060251021914390625 : Int) * (320857759963383381025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10598641168392205631551858478656444432377178528989800586493808265206383415062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01AtanP3 * (q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (10598641168392205631551858478656444432377178528989800586493808265206383415062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10598641168392205631551858478656444432377178528989800586493808265206383415062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10598641168392205631551858478656444432377178528989800586493808265206383415062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F01AtanP3 * (q11EdgeS004G024082F01AtanDown ^ 2)) = q11EdgeS004G024082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01AtanDown ^ 2) 3 q11EdgeS004G024082F01AtanP3 q11EdgeS004G024082F01AtanP4 q11EdgeS004G024082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ced0f4d7522804e3 : q11EdgeS004G024082F01AtanP5 = N3.frac (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanP5_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP5 = N3.frac (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ced0f4d7522804e3
  have hBridge2 : q11EdgeS004G024082F01AtanP4 = N3.frac (10598641168392205631551858478656444432377178528989800586493808265206383415062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a578dbcf61ae4c8
  have hBridge3 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge10 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10598641168392205631551858478656444432377178528989800586493808265206383415062890625 : Int) * (320857759963383381025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01AtanP4 * (q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F01AtanP4 * (q11EdgeS004G024082F01AtanDown ^ 2)) = q11EdgeS004G024082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01AtanDown ^ 2) 4 q11EdgeS004G024082F01AtanP4 q11EdgeS004G024082F01AtanP5 q11EdgeS004G024082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb99cfb6511b0cdb : q11EdgeS004G024082F01AtanP6 = N3.frac (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanP6_exact : (q11EdgeS004G024082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G024082F01AtanP6 = N3.frac (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb99cfb6511b0cdb
  have hBridge2 : q11EdgeS004G024082F01AtanP5 = N3.frac (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ced0f4d7522804e3
  have hBridge3 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17912502895 : Int) * (-17912502895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (320857759963383381025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F01AtanDown ^ 2) = (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanDown) := pow_two q11EdgeS004G024082F01AtanDown
  have hBridge10 : (q11EdgeS004G024082F01AtanDown ^ 2) = N3.frac (320857759963383381025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3400656263946019495083348428328330930270926782223147179347519054106730811814461453815382858322275390625 : Int) * (320857759963383381025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F01AtanP5 * (q11EdgeS004G024082F01AtanDown ^ 2)) = N3.frac (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F01AtanP5 * (q11EdgeS004G024082F01AtanDown ^ 2)) = q11EdgeS004G024082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F01AtanDown ^ 2) 5 q11EdgeS004G024082F01AtanP5 q11EdgeS004G024082F01AtanP6 q11EdgeS004G024082F01AtanP5_exact hBridge19
def q11EdgeS004G024082F01AtanSeries : QI := ⟨((-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365 : Rat) / (1287 * 2 ^ 520)), ((-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS004G024082F01AtanShifted : QI := ⟨((481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807 : Rat) / (613689422607421875 * 2 ^ 520)), ((481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G024082F01AtanPositive : QI := ⟨((2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G024082F01AtanValue : QI := ⟨((368915713989 : Rat) / 274877906944), ((737831427979 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a10401082e053380 : q11EdgeS004G024082F01AtanSeries.lo = N3.frac (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91ef70a527b72e54 : q11EdgeS004G024082F01AtanSeries.hi = N3.frac (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanSeries_exact : atser q11EdgeS004G024082F01AtanRatio = q11EdgeS004G024082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082F01AtanRatio q11EdgeS004G024082F01AtanDown q11EdgeS004G024082F01AtanUp q11EdgeS004G024082F01AtanH0 q11EdgeS004G024082F01AtanP6 q11EdgeS004G024082F01AtanSeries
    q11EdgeS004G024082F01AtanDown_exact q11EdgeS004G024082F01AtanUp_exact q11EdgeS004G024082F01AtanH0_exact q11EdgeS004G024082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F01AtanDown = N3.frac (-17912502895) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082F01AtanUp = N3.frac (-8956251447) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082F01AtanH0 = N3.frac (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e93d0bd72ebd763
  have hBridge7 : q11EdgeS004G024082F01AtanP6 = N3.frac (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb99cfb6511b0cdb
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17912502895 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17912502894 rfl
  have hBridge11 : q11EdgeS004G024082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-17912502895 : Int) * (255620125046952964983430779165019862113408987948238753886771504017022641261834145959756110282108991233689479223336650573399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-4578796229923806996194537458825523962838939314941846789147987067908422190883150592513983878922216572178992418119060104955612997490105 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanH0) = N3.frac (-4578796229923806996194537458825523962838939314941846789147987067908422190883150592513983878922216572178992418119060104955612997490105) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082F01AtanDown) = N3.frac (17912502895) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17912502895) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17912502895 : Int) * (1091126951255168041426915764193559951558182170596689004610975441566490354885991066558444634014500205822129334266465087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) = N3.frac (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) / (13 : Rat)) = N3.frac (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-4578796229923806996194537458825523962838939314941846789147987067908422190883150592513983878922216572178992418119060104955612997490105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanH0) - (((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) / (13 : Rat))) = N3.frac (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-4578796229923806996194537458825523962838939314941846789147987067908422190883150592513983878922216572178992418119060104955612997490105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19544814673170721425771108557038279972641997891750575672508765945833661816884892374672277193481950408766987555112478588257249755859375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-71960524806417161569435063698024957854678960596514880370632557436072879271753711364200333122031559205289730554220111688813592335220328030238547086979120972115 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanH0) + (((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) / (13 : Rat))) = N3.frac (-71960524806417161569435063698024957854678960596514880370632557436072879271753711364200333122031559205289730554220111688813592335220328030238547086979120972115) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8956251447 : Int) * 1099511627776 - (-17912502895 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G024082F01AtanUp - q11EdgeS004G024082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-71960524806417161569435063698024957854678960596514880370632557436072879271753711364200333122031559205289730554220111688813592335220328030238547086979120972115 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanH0) + (((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F01AtanUp - q11EdgeS004G024082F01AtanDown)) = N3.frac (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082F01AtanSeries.lo = N3.frac (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a10401082e053380
  have hBridge53 : q11EdgeS004G024082F01AtanSeries.hi = N3.frac (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91ef70a527b72e54
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanH0) - (((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) / (13 : Rat))) = q11EdgeS004G024082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082F01AtanDown * q11EdgeS004G024082F01AtanH0) + (((-q11EdgeS004G024082F01AtanDown) * q11EdgeS004G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F01AtanUp - q11EdgeS004G024082F01AtanDown)) = q11EdgeS004G024082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4f534c229d111c50 : q11EdgeS004G024082F01AtanShifted.lo = N3.frac (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72fdc1ae72af89d4 : q11EdgeS004G024082F01AtanShifted.hi = N3.frac (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanShifted_exact : atanS q11EdgeS004G024082F01AtanReduced = q11EdgeS004G024082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082F01AtanReduced q11EdgeS004G024082F01AtanRatio q11EdgeS004G024082F01AtanIndex q11EdgeS004G024082F01AtanSeries q11EdgeS004G024082F01AtanShifted
    q11EdgeS004G024082F01AtanIndex_exact q11EdgeS004G024082F01AtanRatio_exact q11EdgeS004G024082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082F01AtanSeries.lo = N3.frac (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a10401082e053380
  have hBridge9 : q11EdgeS004G024082F01AtanSeries.hi = N3.frac (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91ef70a527b72e54
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-71960524806417161569438933571330245657521263276009173950067140551655445885736868099857608187071302413979915665104421114994528198756240300999022022430781128365 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G024082F01AtanSeries.lo) = N3.frac (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-71960524802399471185178381696236842219935155561016434561022739564917144264715857936339294768936725250647016387337414428460342011553886485539303063789925515603 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G024082F01AtanSeries.hi) = N3.frac (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082F01AtanShifted.lo = N3.frac (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f534c229d111c50
  have hBridge21 : q11EdgeS004G024082F01AtanShifted.hi = N3.frac (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72fdc1ae72af89d4
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G024082F01AtanSeries.lo) = q11EdgeS004G024082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G024082F01AtanSeries.hi) = q11EdgeS004G024082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e1a852ae1952e4f7 : q11EdgeS004G024082F01AtanPositive.lo = N3.frac (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8a95de046ff26b3 : q11EdgeS004G024082F01AtanPositive.hi = N3.frac (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F01AtanPositive_exact : atanP q11EdgeS004G024082F01AtanMagnitude = q11EdgeS004G024082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082F01AtanMagnitude q11EdgeS004G024082F01AtanReduced q11EdgeS004G024082F01AtanShifted q11EdgeS004G024082F01AtanPositive
    q11EdgeS004G024082F01AtanReduced_exact q11EdgeS004G024082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F01AtanMagnitude = N3.frac (20730591118987441392949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (20730591118987441392949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15905324665037441392948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082F01AtanShifted.lo = N3.frac (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f534c229d111c50
  have hBridge24 : q11EdgeS004G024082F01AtanShifted.hi = N3.frac (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72fdc1ae72af89d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (481716183052204053722757159807039053023089180389193605733318345083256335811246461694790691035996389808286166796344546350371548405031165812308963309864287112564524770580205969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F01AtanShifted.hi) = N3.frac (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (481716183050288269653173483247742684357027867693017795653901038079270580042035796642619886299302358806997450701708440479747975798008313067370353730207452065153186548834397807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F01AtanShifted.lo) = N3.frac (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082F01AtanPositive.lo = N3.frac (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1a852ae1952e4f7
  have hBridge46 : q11EdgeS004G024082F01AtanPositive.hi = N3.frac (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8a95de046ff26b3
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F01AtanShifted.hi) = q11EdgeS004G024082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F01AtanShifted.lo) = q11EdgeS004G024082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082F01AtanValue_exact : atanI q11EdgeS004G024082F01AtanArgument = q11EdgeS004G024082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082F01AtanArgument q11EdgeS004G024082F01AtanMagnitude q11EdgeS004G024082F01AtanPositive q11EdgeS004G024082F01AtanValue
    q11EdgeS004G024082F01AtanMagnitude_exact q11EdgeS004G024082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F01AtanArgument = N3.frac (20730591118987441392949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (20730591118987441392949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20730591118987441392949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F01AtanPositive.lo = N3.frac (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1a852ae1952e4f7
  have hBridge10 : q11EdgeS004G024082F01AtanPositive.hi = N3.frac (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8a95de046ff26b3
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1475662855956 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2104360767592372784915628682379091803237950857812456933252753216964846474295725874544668548521412161784989751230948331902915155865993006378939199578533948810422456737842855936 rfl
  have hInt13 : (2827051385299295507701952644173732155109686935886795902536364844441403257643710917249295872921130374689810522631920181422518339517787704960134432687080704907933320905440652911 : Int) * 1099511627776 < ((1475662855956 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2066088588794508437858887529468251213458298816255258779744778405015623690682201522715755890307163341605830005136573791516148721284244050877707925229507189577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G024082F01AtanPositive.lo) = N3.frac (1475662855956) 1099511627776 := root129_rdn_cert (1475662855956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1475662855958 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2104360783806687463066973899051733556761859276609896181268092680918730534384025209551999125400866949644283664489953827483387426144454196894598457937845034116188161206206332927 rfl
  have hInt17 : (2827051385301211291782068455013934360242515686432514512888039197228532574373084072278315988147756446071436160248614883918774890030990982233545198789673926207493743664705278353 : Int) * 1099511627776 ≤ (1475662855958 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2066072374479830286513670856826497689549880018816010764405314451131563602382866515385179010852375482311916746131078211043878442823053535218449565918421883811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G024082F01AtanPositive.hi) = N3.frac (1475662855958) 1099511627776 := root129_rup_cert (1475662855958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082F01AtanValue.lo = N3.frac (368915713989) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G024082F01AtanValue.hi = N3.frac (737831427979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1475662855956 : Int) * 274877906944 = (368915713989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082F01AtanPositive.lo) = q11EdgeS004G024082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1475662855958 : Int) * 549755813888 = (737831427979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082F01AtanPositive.hi) = q11EdgeS004G024082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082F01 : EV := ⟨⟨((1156459131877 : Rat) / 549755813888), ((1156459131881 : Rat) / 549755813888)⟩, ⟨((2825917358345 : Rat) / 2199023255552), ((706479339587 : Rat) / 549755813888)⟩, ⟨((368915713989 : Rat) / 274877906944), ((737831427979 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G024082F01AtU_exact : edge q11EdgeS004G024082F01U q11EdgeS004G024082Y = q11EdgeS004G024082F01 := by
  refine q11Edge082_exact q11EdgeS004G024082F01U q11EdgeS004G024082Y q11EdgeS004G024082F01LogArgument q11EdgeS004G024082F01AtanArgument q11EdgeS004G024082F01LogValue q11EdgeS004G024082F01AtanValue q11EdgeS004G024082F01
    q11EdgeS004G024082F01LogArgument_exact q11EdgeS004G024082F01AtanArgument_exact q11EdgeS004G024082F01LogValue_exact q11EdgeS004G024082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F01U = N3.frac (20730591118987441392949) (5887976825446319005000) := rfl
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
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (20730591118987441392949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20730591118987441392949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082F01LogValue.lo = N3.frac (2825917358345) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082F01LogValue.hi = N3.frac (706479339587) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2825917358345 : Int) * (2199023255552 : Int) = (2825917358345 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) = N3.frac (2825917358345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (706479339587 : Int) * (549755813888 : Int) = (706479339587 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) = N3.frac (706479339587) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082F01AtanValue.lo = N3.frac (368915713989) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G024082F01AtanValue.hi = N3.frac (737831427979) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2825917358345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (626894102793 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) - (1 : Rat)) = N3.frac (626894102793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20730591118987441392949 : Int) * (626894102793 : Int) * (12947797967307694453789829365760000 : Int) = (12995885319906165978667433511406557 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) - (1 : Rat))) = N3.frac (12995885319906165978667433511406557) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (368915713989 : Int) * (2528866790489784073005826048 : Int) = (2781432217259585061416484375 : Int) * 1177595365089263801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.lo) = N3.frac (2781432217259585061416484375) (2528866790489784073005826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12995885319906165978667433511406557 : Int) * 2528866790489784073005826048 + (2781432217259585061416484375 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (27236818272275241493119833511406557 : Int) * 12947797967307694453789829365760000 * 2528866790489784073005826048 := rfl
  have hBridge57 : ((q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.lo)) = N3.frac (27236818272275241493119833511406557) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((706479339587 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (156723525699 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) - (1 : Rat)) = N3.frac (156723525699) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20730591118987441392949 : Int) * (156723525699 : Int) * (3236949491826923613447457341440000 : Int) = (3248971329992089438006098958896351 : Int) * 5887976825446319005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) - (1 : Rat))) = N3.frac (3248971329992089438006098958896351) (3236949491826923613447457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (737831427979 : Int) * (5057733580979568146011652096 : Int) = (5562864434526709601667265625 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.hi) = N3.frac (5562864434526709601667265625) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3236949491826923613447457341440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3248971329992089438006098958896351 : Int) * 5057733580979568146011652096 + (5562864434526709601667265625 : Int) * 3236949491826923613447457341440000) * (3236949491826923613447457341440000 : Int) = (6809204568089183583073148958896351 : Int) * 3236949491826923613447457341440000 * 5057733580979568146011652096 := rfl
  have hBridge77 : ((q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.hi)) = N3.frac (6809204568089183583073148958896351) (3236949491826923613447457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2312918263754 : Int) * 12947797967307694453789829365760000 ≤ (27236818272275241493119833511406557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5567635259377326879195133726687232 rfl
  have hInt80 : (27236818272275241493119833511406557 : Int) * 1099511627776 < ((2312918263754 : Int)+1) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7380162707930367574594695639072767 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.lo))) = N3.frac (2312918263754) 1099511627776 := root129_rdn_cert (2312918263754 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3236949491826923613447457341440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2312918263762 : Int)-1) * 3236949491826923613447457341440000 < (6809204568089183583073148958896351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133843434788786510728848920805375 rfl
  have hInt84 : (6809204568089183583073148958896351 : Int) * 1099511627776 ≤ (2312918263762 : Int) * 3236949491826923613447457341440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2103106057038137102718608420634624 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.hi))) = N3.frac (2312918263762) 1099511627776 := root129_rup_cert (2312918263762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082F01.g.lo = N3.frac (1156459131877) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2312918263754 : Int) * 549755813888 = (1156459131877 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.lo))) = q11EdgeS004G024082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082F01.g.hi = N3.frac (1156459131881) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2312918263762 : Int) * 549755813888 = (1156459131881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F01AtanValue.hi))) = q11EdgeS004G024082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082F01.l.lo = N3.frac (2825917358345) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2825917358345 : Int) * 2199023255552 = (2825917358345 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.lo) = q11EdgeS004G024082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082F01.l.hi = N3.frac (706479339587) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (706479339587 : Int) * 549755813888 = (706479339587 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F01LogValue.hi) = q11EdgeS004G024082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082F01.a.lo = N3.frac (368915713989) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (368915713989 : Int) * 274877906944 = (368915713989 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G024082F01AtanValue.lo = q11EdgeS004G024082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082F01.a.hi = N3.frac (737831427979) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (737831427979 : Int) * 549755813888 = (737831427979 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G024082F01AtanValue.hi = q11EdgeS004G024082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082F01_exact : edge (q11EdgeS004G024082X + frequencyEdge 1) q11EdgeS004G024082Y = q11EdgeS004G024082F01 := by
  rw [q11EdgeS004G024082F01U_exact]
  exact q11EdgeS004G024082F01AtU_exact

end Li2Lean.P0.Q11Data
end
