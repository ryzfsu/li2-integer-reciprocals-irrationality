/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P06U : Rat := ((17578458435241677081 : Rat) / 12501340258005845000)
def q11EdgeS000G013082P06LogArgument : Rat := ((309090056547124917327409664281480680561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082P06AtanArgument : Rat := ((5859486145080559027 : Rat) / 98801477500000000)
theorem q11EdgeS000G013082P06U_exact : q11EdgeS000G013082X - pinnedEdge 6 = q11EdgeS000G013082P06U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (32 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (17578458435241677081 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 6) = N3.frac (17578458435241677081) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P06U = N3.frac (17578458435241677081) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17578458435241677081 : Int) * 12501340258005845000 = (17578458435241677081 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 6) = q11EdgeS000G013082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P06LogArgument_exact : q11EdgeS000G013082P06U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P06LogArgument := by
  have hBridge1 : q11EdgeS000G013082P06U = N3.frac (17578458435241677081) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17578458435241677081 : Int) * (17578458435241677081 : Int) * (156283508246437647231616054164025000000 : Int) = (309002200959519270271159664281480680561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082P06U * q11EdgeS000G013082P06U) = N3.frac (309002200959519270271159664281480680561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06U ^ 2) = (q11EdgeS000G013082P06U * q11EdgeS000G013082P06U) := pow_two q11EdgeS000G013082P06U
  have hBridge8 : (q11EdgeS000G013082P06U ^ 2) = N3.frac (309002200959519270271159664281480680561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309002200959519270271159664281480680561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (309090056547124917327409664281480680561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P06U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (309090056547124917327409664281480680561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P06LogArgument = N3.frac (309090056547124917327409664281480680561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309090056547124917327409664281480680561 : Int) * 156283508246437647231616054164025000000 = (309090056547124917327409664281480680561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P06U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P06AtanArgument_exact : q11EdgeS000G013082P06U / q11EdgeS000G013082Y = q11EdgeS000G013082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P06U = N3.frac (17578458435241677081) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17578458435241677081 : Int) * 2500268051601169 * (98801477500000000 : Int) = (5859486145080559027 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P06U / q11EdgeS000G013082Y) = N3.frac (5859486145080559027) (98801477500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P06AtanArgument = N3.frac (5859486145080559027) (98801477500000000) := rfl
  have hInt10 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5859486145080559027 : Int) * 98801477500000000 = (5859486145080559027 : Int) * 98801477500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P06U / q11EdgeS000G013082Y) = q11EdgeS000G013082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P06LogK : Int := 1
def q11EdgeS000G013082P06LogDown : Rat := ((1087280785467 : Rat) / 1099511627776)
def q11EdgeS000G013082P06LogUp : Rat := ((271820196367 : Rat) / 274877906944)
def q11EdgeS000G013082P06LogY : Rat := ((-12230842309 : Rat) / 2186792413243)
theorem q11EdgeS000G013082P06LogK_exact : logRed q11EdgeS000G013082P06LogArgument = q11EdgeS000G013082P06LogK := by
  have hBridge1 : q11EdgeS000G013082P06LogArgument = N3.frac (309090056547124917327409664281480680561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-673120289700164515511592442680022959 : Int) * 309090056547124917327409664281480680561 + (1331265152292122238451327107171570817 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P06LogArgument.num = (309090056547124917327409664281480680561 : Int) ∧ q11EdgeS000G013082P06LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (-673120289700164515511592442680022959) (1331265152292122238451327107171570817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 309090056547124917327409664281480680561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309090056547124917327409664281480680561 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309090056547124917327409664281480680561 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (312567016492875294463232108328050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309090056547124917327409664281480680561 : Int) * 1 * (312567016492875294463232108328050000000 : Int) = (309090056547124917327409664281480680561 : Int) * 156283508246437647231616054164025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P06LogArgument / pow2z (1 : Int)) = N3.frac (309090056547124917327409664281480680561) (312567016492875294463232108328050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (312567016492875294463232108328050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312567016492875294463232108328049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (309090056547124917327409664281480680561 : Int) * 3 ≤ (4 : Int) * 312567016492875294463232108328050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322997896330126425870699440467757958317 rfl
  have hBridge42 : (q11EdgeS000G013082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (312567016492875294463232108328050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312567016492875294463232108328049999999 rfl
  have hInt45 : (2 : Int) * 312567016492875294463232108328050000000 ≤ (309090056547124917327409664281480680561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302136136655624163055764776188342041683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309090056547124917327409664281480680561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G013082P06LogDown_exact : rdn (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK) = q11EdgeS000G013082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogArgument = N3.frac (309090056547124917327409664281480680561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312567016492875294463232108328050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309090056547124917327409664281480680561 : Int) * 1 * (312567016492875294463232108328050000000 : Int) = (309090056547124917327409664281480680561 : Int) * 156283508246437647231616054164025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK) = N3.frac (309090056547124917327409664281480680561) (312567016492875294463232108328050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (312567016492875294463232108328050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087280785467 : Int) * 312567016492875294463232108328050000000 ≤ (309090056547124917327409664281480680561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55010130207704621267872426672040862336 rfl
  have hInt18 : (309090056547124917327409664281480680561 : Int) * 1099511627776 < ((1087280785467 : Int)+1) * 312567016492875294463232108328050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257556886285170673195359681656009137663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK)) = N3.frac (1087280785467) 1099511627776 := root129_rdn_cert (1087280785467 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P06LogDown = N3.frac (1087280785467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087280785467 : Int) * 1099511627776 = (1087280785467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK)) = q11EdgeS000G013082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P06LogUp_exact : rup (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK) = q11EdgeS000G013082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogArgument = N3.frac (309090056547124917327409664281480680561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312567016492875294463232108328050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309090056547124917327409664281480680561 : Int) * 1 * (312567016492875294463232108328050000000 : Int) = (309090056547124917327409664281480680561 : Int) * 156283508246437647231616054164025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK) = N3.frac (309090056547124917327409664281480680561) (312567016492875294463232108328050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (312567016492875294463232108328050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087280785468 : Int)-1) * 312567016492875294463232108328050000000 < (309090056547124917327409664281480680561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55010130207704621267872426672040862335 rfl
  have hInt18 : (309090056547124917327409664281480680561 : Int) * 1099511627776 ≤ (1087280785468 : Int) * 312567016492875294463232108328050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257556886285170673195359681656009137664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK)) = N3.frac (1087280785468) 1099511627776 := root129_rup_cert (1087280785468 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P06LogUp = N3.frac (271820196367) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087280785468 : Int) * 274877906944 = (271820196367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P06LogArgument / pow2z q11EdgeS000G013082P06LogK)) = q11EdgeS000G013082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P06LogY_exact : logCoordinate q11EdgeS000G013082P06LogDown = q11EdgeS000G013082P06LogY := by
  have hBridge1 : q11EdgeS000G013082P06LogDown = N3.frac (1087280785467) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087280785467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12230842309 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P06LogDown - (1 : Rat)) = N3.frac (-12230842309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087280785467 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186792413243 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P06LogDown + (1 : Rat)) = N3.frac (2186792413243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12230842309 : Int) * 1099511627776 * (2186792413243 : Int) = (-12230842309 : Int) * 1099511627776 * (2186792413243 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P06LogDown - (1 : Rat)) / (q11EdgeS000G013082P06LogDown + (1 : Rat))) = N3.frac (-12230842309) (2186792413243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P06LogDown = ((q11EdgeS000G013082P06LogDown - (1 : Rat)) / (q11EdgeS000G013082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P06LogDown = N3.frac (-12230842309) (2186792413243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt23 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12230842309 : Int) * 2186792413243 = (-12230842309 : Int) * 2186792413243 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P06LogDown = q11EdgeS000G013082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P06LogH0 : Rat := ((1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556 : Rat) / 1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255)
def q11EdgeS000G013082P06LogH1 : Rat := ((86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221 : Rat) / 258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495)
def q11EdgeS000G013082P06LogH2 : Rat := ((10826554085194536433586546056542951153196978819029801836189876111513850364576 : Rat) / 54131560856833261833961254960399543319617725104354944880518033767506410081255)
def q11EdgeS000G013082P06LogH3 : Rat := ((2263997773401382694166185886783559192595716435760255 : Rat) / 15847598822061364211709983944328599756717270401841893)
def q11EdgeS000G013082P06LogH4 : Rat := ((52604017986320869119610868 : Rat) / 473424044803097224495927851)
def q11EdgeS000G013082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P06LogP1 : Rat := ((149593503587624451481 : Rat) / 4782061058617143681777049)
def q11EdgeS000G013082P06LogP2 : Rat := ((22378216315620609636295151864346123093361 : Rat) / 22868107968342516900014406846073015521958543148401)
def q11EdgeS000G013082P06LogP3 : Rat := ((3347635782695427702078673218931278881311053137048164577717641 : Rat) / 109356688599663155220123747394746552160843889099706959354581886399002848649)
def q11EdgeS000G013082P06LogP4 : Rat := ((500784565468708452601757923532888557907979049054420920701669691545565787522276321 : Rat) / 522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801)
def q11EdgeS000G013082P06LogP5 : Rat := ((74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401 : Rat) / 2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249)
def q11EdgeS000G013082P06LogP6 : Rat := ((11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881 : Rat) / 11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201)
theorem q11EdgeS000G013082P06LogH6_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 6 0 = q11EdgeS000G013082P06LogH6 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P06LogH5_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 5 1 = q11EdgeS000G013082P06LogH5 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (149593503587624451481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782061058617143681777049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH6)) = q11EdgeS000G013082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 5 0 q11EdgeS000G013082P06LogH6 q11EdgeS000G013082P06LogH5 q11EdgeS000G013082P06LogH6_exact hBridge32
theorem q11EdgeS000G013082P06LogH4_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 4 2 = q11EdgeS000G013082P06LogH4 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH4 = N3.frac (52604017986320869119610868) (473424044803097224495927851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52602671644788580499547539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (149593503587624451481 : Int) * (1 : Int) * (52602671644788580499547539 : Int) = (149593503587624451481 : Int) * 4782061058617143681777049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH5) = N3.frac (149593503587624451481) (52602671644788580499547539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52602671644788580499547539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473424044803097224495927851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52602671644788580499547539 + (149593503587624451481 : Int) * 9) * (473424044803097224495927851 : Int) = (52604017986320869119610868 : Int) * 9 * 52602671644788580499547539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH5)) = N3.frac (52604017986320869119610868) (473424044803097224495927851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473424044803097224495927851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473424044803097224495927851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52604017986320869119610868 : Int) * 473424044803097224495927851 = (52604017986320869119610868 : Int) * 473424044803097224495927851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH5)) = q11EdgeS000G013082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 4 1 q11EdgeS000G013082P06LogH5 q11EdgeS000G013082P06LogH4 q11EdgeS000G013082P06LogH5_exact hBridge32
theorem q11EdgeS000G013082P06LogH3_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 3 3 = q11EdgeS000G013082P06LogH3 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH3 = N3.frac (2263997773401382694166185886783559192595716435760255) (15847598822061364211709983944328599756717270401841893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P06LogH4 = N3.frac (52604017986320869119610868) (473424044803097224495927851) := rfl
  have hInt19 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473424044803097224495927851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2263942688865909173101426277761228536673895771691699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (149593503587624451481 : Int) * (52604017986320869119610868 : Int) * (2263942688865909173101426277761228536673895771691699 : Int) = (7869219353360152108515574618665131688666295508 : Int) * 4782061058617143681777049 * 473424044803097224495927851 := rfl
  have hBridge23 : ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH4) = N3.frac (7869219353360152108515574618665131688666295508) (2263942688865909173101426277761228536673895771691699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2263942688865909173101426277761228536673895771691699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15847598822061364211709983944328599756717270401841893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2263942688865909173101426277761228536673895771691699 + (7869219353360152108515574618665131688666295508 : Int) * 7) * (15847598822061364211709983944328599756717270401841893 : Int) = (2263997773401382694166185886783559192595716435760255 : Int) * 7 * 2263942688865909173101426277761228536673895771691699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH4)) = N3.frac (2263997773401382694166185886783559192595716435760255) (15847598822061364211709983944328599756717270401841893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15847598822061364211709983944328599756717270401841893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15847598822061364211709983944328599756717270401841893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2263997773401382694166185886783559192595716435760255 : Int) * 15847598822061364211709983944328599756717270401841893 = (2263997773401382694166185886783559192595716435760255 : Int) * 15847598822061364211709983944328599756717270401841893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH4)) = q11EdgeS000G013082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 3 2 q11EdgeS000G013082P06LogH4 q11EdgeS000G013082P06LogH3 q11EdgeS000G013082P06LogH4_exact hBridge32
theorem q11EdgeS000G013082P06LogH2_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 2 4 = q11EdgeS000G013082P06LogH2 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH2 = N3.frac (10826554085194536433586546056542951153196978819029801836189876111513850364576) (54131560856833261833961254960399543319617725104354944880518033767506410081255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P06LogH3 = N3.frac (2263997773401382694166185886783559192595716435760255) (15847598822061364211709983944328599756717270401841893) := rfl
  have hInt19 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15847598822061364211709983944328599756717270401841893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10826312171366652366792250992079908663923545020870988976103606753501282016251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (149593503587624451481 : Int) * (2263997773401382694166185886783559192595716435760255 : Int) * (10826312171366652366792250992079908663923545020870988976103606753501282016251 : Int) = (48382765576813358859012892608497854686759631762572017253871602513669665 : Int) * 4782061058617143681777049 * 15847598822061364211709983944328599756717270401841893 := rfl
  have hBridge23 : ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH3) = N3.frac (48382765576813358859012892608497854686759631762572017253871602513669665) (10826312171366652366792250992079908663923545020870988976103606753501282016251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10826312171366652366792250992079908663923545020870988976103606753501282016251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54131560856833261833961254960399543319617725104354944880518033767506410081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10826312171366652366792250992079908663923545020870988976103606753501282016251 + (48382765576813358859012892608497854686759631762572017253871602513669665 : Int) * 5) * (54131560856833261833961254960399543319617725104354944880518033767506410081255 : Int) = (10826554085194536433586546056542951153196978819029801836189876111513850364576 : Int) * 5 * 10826312171366652366792250992079908663923545020870988976103606753501282016251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH3)) = N3.frac (10826554085194536433586546056542951153196978819029801836189876111513850364576) (54131560856833261833961254960399543319617725104354944880518033767506410081255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54131560856833261833961254960399543319617725104354944880518033767506410081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54131560856833261833961254960399543319617725104354944880518033767506410081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10826554085194536433586546056542951153196978819029801836189876111513850364576 : Int) * 54131560856833261833961254960399543319617725104354944880518033767506410081255 = (10826554085194536433586546056542951153196978819029801836189876111513850364576 : Int) * 54131560856833261833961254960399543319617725104354944880518033767506410081255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH3)) = q11EdgeS000G013082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 2 3 q11EdgeS000G013082P06LogH3 q11EdgeS000G013082P06LogH2 q11EdgeS000G013082P06LogH3_exact hBridge32
theorem q11EdgeS000G013082P06LogH1_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 1 5 = q11EdgeS000G013082P06LogH1 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH1 = N3.frac (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221) (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P06LogH2 = N3.frac (10826554085194536433586546056542951153196978819029801836189876111513850364576) (54131560856833261833961254960399543319617725104354944880518033767506410081255) := rfl
  have hInt19 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54131560856833261833961254960399543319617725104354944880518033767506410081255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (149593503587624451481 : Int) * (10826554085194536433586546056542951153196978819029801836189876111513850364576 : Int) * (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) = (1619582157385159047303157493233460244982020993069822196150238209240578074048422458746283873137056 : Int) * 4782061058617143681777049 * 54131560856833261833961254960399543319617725104354944880518033767506410081255 := rfl
  have hBridge23 : ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH2) = N3.frac (1619582157385159047303157493233460244982020993069822196150238209240578074048422458746283873137056) (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 + (1619582157385159047303157493233460244982020993069822196150238209240578074048422458746283873137056 : Int) * 3) * (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) = (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221 : Int) * 3 * 258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH2)) = N3.frac (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221) (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221 : Int) * 258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 = (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221 : Int) * 258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH2)) = q11EdgeS000G013082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 1 4 q11EdgeS000G013082P06LogH2 q11EdgeS000G013082P06LogH1 q11EdgeS000G013082P06LogH2_exact hBridge32
theorem q11EdgeS000G013082P06LogH0_exact : hsum (q11EdgeS000G013082P06LogY ^ 2) 0 6 = q11EdgeS000G013082P06LogH0 := by
  have hBridge1 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt2 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge6 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge8 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P06LogH0 = N3.frac (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556) (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P06LogH1 = N3.frac (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221) (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495) := rfl
  have hInt19 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (149593503587624451481 : Int) * (86288429320699520286656719047701592527640386443925108236721185449892687086597719421604849032834509221 : Int) * (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) = (12908188461156542598833635808498991738637122715245320426119635258008919737292285659664160070233966247304383002637961606301 : Int) * 4782061058617143681777049 * 258860429215626405382828247670625077202186213268796115243575105635050339525571012997438308246884116495 := rfl
  have hBridge23 : ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH1) = N3.frac (12908188461156542598833635808498991738637122715245320426119635258008919737292285659664160070233966247304383002637961606301) (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 + (12908188461156542598833635808498991738637122715245320426119635258008919737292285659664160070233966247304383002637961606301 : Int) * 1) * (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) = (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556 : Int) * 1 * 1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH1)) = N3.frac (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556) (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556 : Int) * 1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 = (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556 : Int) * 1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P06LogY ^ 2) * q11EdgeS000G013082P06LogH1)) = q11EdgeS000G013082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 0 5 q11EdgeS000G013082P06LogH1 q11EdgeS000G013082P06LogH0 q11EdgeS000G013082P06LogH1_exact hBridge32
theorem q11EdgeS000G013082P06LogP0_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P06LogP0 := by
  have hBridge1 : q11EdgeS000G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P06LogP1_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P06LogP1 := by
  have hBridge1 : q11EdgeS000G013082P06LogP1 = N3.frac (149593503587624451481) (4782061058617143681777049) := rfl
  have hBridge2 : q11EdgeS000G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt4 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge8 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge10 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (149593503587624451481 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 1 * 4782061058617143681777049 := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogP0 * (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149593503587624451481 : Int) * 4782061058617143681777049 = (149593503587624451481 : Int) * 4782061058617143681777049 := rfl
  have hBridge19 : (q11EdgeS000G013082P06LogP0 * (q11EdgeS000G013082P06LogY ^ 2)) = q11EdgeS000G013082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 0 q11EdgeS000G013082P06LogP0 q11EdgeS000G013082P06LogP1 q11EdgeS000G013082P06LogP0_exact hBridge19
theorem q11EdgeS000G013082P06LogP2_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P06LogP2 := by
  have hBridge1 : q11EdgeS000G013082P06LogP2 = N3.frac (22378216315620609636295151864346123093361) (22868107968342516900014406846073015521958543148401) := rfl
  have hBridge2 : q11EdgeS000G013082P06LogP1 = N3.frac (149593503587624451481) (4782061058617143681777049) := rfl
  have hBridge3 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt4 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge8 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge10 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge9.trans hBridge8
  have hInt11 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22868107968342516900014406846073015521958543148401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149593503587624451481 : Int) * (149593503587624451481 : Int) * (22868107968342516900014406846073015521958543148401 : Int) = (22378216315620609636295151864346123093361 : Int) * 4782061058617143681777049 * 4782061058617143681777049 := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogP1 * (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (22378216315620609636295151864346123093361) (22868107968342516900014406846073015521958543148401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22868107968342516900014406846073015521958543148401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22868107968342516900014406846073015521958543148401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22378216315620609636295151864346123093361 : Int) * 22868107968342516900014406846073015521958543148401 = (22378216315620609636295151864346123093361 : Int) * 22868107968342516900014406846073015521958543148401 := rfl
  have hBridge19 : (q11EdgeS000G013082P06LogP1 * (q11EdgeS000G013082P06LogY ^ 2)) = q11EdgeS000G013082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 1 q11EdgeS000G013082P06LogP1 q11EdgeS000G013082P06LogP2 q11EdgeS000G013082P06LogP1_exact hBridge19
theorem q11EdgeS000G013082P06LogP3_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P06LogP3 := by
  have hBridge1 : q11EdgeS000G013082P06LogP3 = N3.frac (3347635782695427702078673218931278881311053137048164577717641) (109356688599663155220123747394746552160843889099706959354581886399002848649) := rfl
  have hBridge2 : q11EdgeS000G013082P06LogP2 = N3.frac (22378216315620609636295151864346123093361) (22868107968342516900014406846073015521958543148401) := rfl
  have hBridge3 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt4 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge8 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge10 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge9.trans hBridge8
  have hInt11 : (22868107968342516900014406846073015521958543148401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109356688599663155220123747394746552160843889099706959354581886399002848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22378216315620609636295151864346123093361 : Int) * (149593503587624451481 : Int) * (109356688599663155220123747394746552160843889099706959354581886399002848649 : Int) = (3347635782695427702078673218931278881311053137048164577717641 : Int) * 22868107968342516900014406846073015521958543148401 * 4782061058617143681777049 := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogP2 * (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (3347635782695427702078673218931278881311053137048164577717641) (109356688599663155220123747394746552160843889099706959354581886399002848649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109356688599663155220123747394746552160843889099706959354581886399002848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109356688599663155220123747394746552160843889099706959354581886399002848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3347635782695427702078673218931278881311053137048164577717641 : Int) * 109356688599663155220123747394746552160843889099706959354581886399002848649 = (3347635782695427702078673218931278881311053137048164577717641 : Int) * 109356688599663155220123747394746552160843889099706959354581886399002848649 := rfl
  have hBridge19 : (q11EdgeS000G013082P06LogP2 * (q11EdgeS000G013082P06LogY ^ 2)) = q11EdgeS000G013082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 2 q11EdgeS000G013082P06LogP2 q11EdgeS000G013082P06LogP3 q11EdgeS000G013082P06LogP2_exact hBridge19
theorem q11EdgeS000G013082P06LogP4_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P06LogP4 := by
  have hBridge1 : q11EdgeS000G013082P06LogP4 = N3.frac (500784565468708452601757923532888557907979049054420920701669691545565787522276321) (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801) := rfl
  have hBridge2 : q11EdgeS000G013082P06LogP3 = N3.frac (3347635782695427702078673218931278881311053137048164577717641) (109356688599663155220123747394746552160843889099706959354581886399002848649) := rfl
  have hBridge3 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt4 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge8 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge10 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge9.trans hBridge8
  have hInt11 : (109356688599663155220123747394746552160843889099706959354581886399002848649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3347635782695427702078673218931278881311053137048164577717641 : Int) * (149593503587624451481 : Int) * (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 : Int) = (500784565468708452601757923532888557907979049054420920701669691545565787522276321 : Int) * 109356688599663155220123747394746552160843889099706959354581886399002848649 * 4782061058617143681777049 := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogP3 * (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (500784565468708452601757923532888557907979049054420920701669691545565787522276321) (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (500784565468708452601757923532888557907979049054420920701669691545565787522276321 : Int) * 522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 = (500784565468708452601757923532888557907979049054420920701669691545565787522276321 : Int) * 522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 := rfl
  have hBridge19 : (q11EdgeS000G013082P06LogP3 * (q11EdgeS000G013082P06LogY ^ 2)) = q11EdgeS000G013082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 3 q11EdgeS000G013082P06LogP3 q11EdgeS000G013082P06LogP4 q11EdgeS000G013082P06LogP3_exact hBridge19
theorem q11EdgeS000G013082P06LogP5_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P06LogP5 := by
  have hBridge1 : q11EdgeS000G013082P06LogP5 = N3.frac (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401) (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249) := rfl
  have hBridge2 : q11EdgeS000G013082P06LogP4 = N3.frac (500784565468708452601757923532888557907979049054420920701669691545565787522276321) (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801) := rfl
  have hBridge3 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt4 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge8 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge10 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge9.trans hBridge8
  have hInt11 : (522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500784565468708452601757923532888557907979049054420920701669691545565787522276321 : Int) * (149593503587624451481 : Int) * (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 : Int) = (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401 : Int) * 522950362051770515924905550849747630711487299532921444936515364919293615203173763631188501508856801 * 4782061058617143681777049 := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogP4 * (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401) (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401 : Int) * 2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 = (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401 : Int) * 2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 := rfl
  have hBridge19 : (q11EdgeS000G013082P06LogP4 * (q11EdgeS000G013082P06LogY ^ 2)) = q11EdgeS000G013082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 4 q11EdgeS000G013082P06LogP4 q11EdgeS000G013082P06LogP5 q11EdgeS000G013082P06LogP4_exact hBridge19
theorem q11EdgeS000G013082P06LogP6_exact : (q11EdgeS000G013082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P06LogP6 := by
  have hBridge1 : q11EdgeS000G013082P06LogP6 = N3.frac (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881) (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201) := rfl
  have hBridge2 : q11EdgeS000G013082P06LogP5 = N3.frac (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401) (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249) := rfl
  have hBridge3 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hInt4 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge8 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge10 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge9.trans hBridge8
  have hInt11 : (2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74914117691070189904107169868907222238432118102836956738092072352640320407716564402919880196139681401 : Int) * (149593503587624451481 : Int) * (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 : Int) = (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881 : Int) * 2500780561957508275980330111693748512810846112478526698519228624625930289616959470469459611092864918242456792179980149360249 * 4782061058617143681777049 := rfl
  have hBridge15 : (q11EdgeS000G013082P06LogP5 * (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881) (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881 : Int) * 11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 = (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881 : Int) * 11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 := rfl
  have hBridge19 : (q11EdgeS000G013082P06LogP5 * (q11EdgeS000G013082P06LogY ^ 2)) = q11EdgeS000G013082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06LogY ^ 2) 5 q11EdgeS000G013082P06LogP5 q11EdgeS000G013082P06LogP6 q11EdgeS000G013082P06LogP5_exact hBridge19
def q11EdgeS000G013082P06LogPositive : QI := ⟨((749824006495 : Rat) / 1099511627776), ((749824006497 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P06LogPositive_exact : logPos q11EdgeS000G013082P06LogArgument q11EdgeS000G013082P06LogK = q11EdgeS000G013082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P06LogArgument q11EdgeS000G013082P06LogK q11EdgeS000G013082P06LogDown q11EdgeS000G013082P06LogUp q11EdgeS000G013082P06LogY q11EdgeS000G013082P06LogH0 q11EdgeS000G013082P06LogP6 q11EdgeS000G013082P06LogPositive
    q11EdgeS000G013082P06LogDown_exact q11EdgeS000G013082P06LogUp_exact q11EdgeS000G013082P06LogY_exact q11EdgeS000G013082P06LogH0_exact q11EdgeS000G013082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06LogDown = N3.frac (1087280785467) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082P06LogUp = N3.frac (271820196367) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G013082P06LogY = N3.frac (-12230842309) (2186792413243) := rfl
  have hBridge7 : q11EdgeS000G013082P06LogH0 = N3.frac (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556) (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255) := rfl
  have hBridge8 : q11EdgeS000G013082P06LogP6 = N3.frac (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881) (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087280785467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087280785466 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186792413243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186792413242 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12230842309 : Int) * 1 < (0 : Int) * 2186792413243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12230842308 rfl
  have hBridge16 : q11EdgeS000G013082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082P06LogY) = N3.frac (12230842309) (2186792413243) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12230842309) (2186792413243))
  have hInt18 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12230842309 : Int) * (1237899286357427753152862238924214012833107462799585961087444288825093502280132230168042171651038368496263416512092811894929556 : Int) * (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) = (-15140550965861333859672835616282743392729839711952819560550741256442369508568829250853816372725760461186431303084993973859282876099384804 : Int) * 2186792413243 * 1237886378168966596610263405288405513841368825676870715767018169189835493360394937882382507490968134530016112129090173933323255 := rfl
  have hBridge22 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0) = N3.frac (-15140550965861333859672835616282743392729839711952819560550741256442369508568829250853816372725760461186431303084993973859282876099384804) (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15140550965861333859672835616282743392729839711952819560550741256442369508568829250853816372725760461186431303084993973859282876099384804 : Int) * (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) = (-30281101931722667719345671232565486785459679423905639121101482512884739017137658501707632745451520922372862606169987947718565752198769608 : Int) * 1 * 2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) = N3.frac (-30281101931722667719345671232565486785459679423905639121101482512884739017137658501707632745451520922372862606169987947718565752198769608) (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26151599735599472995482278604203107252101748500175768301365554377987680599491081437728368292042703824435012734301823459769778513333965650804995920817492573436843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12230842309 : Int) * (11206665333582828843028824182377361839902458919451132993943223692957597823527542581826424743864466893126352679920722604881 : Int) * (26151599735599472995482278604203107252101748500175768301365554377987680599491081437728368292042703824435012734301823459769778513333965650804995920817492573436843 : Int) = (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * 2186792413243 * 11958885341483697500601187659030449842226221949360127200912802631058821750239805570616864737760915989221108637951495426533458127873217258016801125201 := rfl
  have hBridge32 : ((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) = N3.frac (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229) (26151599735599472995482278604203107252101748500175768301365554377987680599491081437728368292042703824435012734301823459769778513333965650804995920817492573436843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186792413243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12230842309 : Int) * (-12230842309 : Int) * (4782061058617143681777049 : Int) = (149593503587624451481 : Int) * 2186792413243 * 2186792413243 := rfl
  have hBridge37 : (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) = N3.frac (149593503587624451481) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082P06LogY ^ 2) = (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogY) := pow_two q11EdgeS000G013082P06LogY
  have hBridge39 : (q11EdgeS000G013082P06LogY ^ 2) = N3.frac (149593503587624451481) (4782061058617143681777049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782061058617143681777049 - (149593503587624451481 : Int) * 1) * (4782061058617143681777049 : Int) = (4781911465113556057325568 : Int) * 1 * 4782061058617143681777049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2)) = N3.frac (4781911465113556057325568) (4782061058617143681777049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26151599735599472995482278604203107252101748500175768301365554377987680599491081437728368292042703824435012734301823459769778513333965650804995920817492573436843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782061058617143681777049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26150781655407498030239443326069022987947656222275026054199390704185361299721637008296554952180108456282416006508118655763365349372620600568357148761343683198976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4781911465113556057325568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * 4782061058617143681777049 * (26150781655407498030239443326069022987947656222275026054199390704185361299721637008296554952180108456282416006508118655763365349372620600568357148761343683198976 : Int) = (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * 26151599735599472995482278604203107252101748500175768301365554377987680599491081437728368292042703824435012734301823459769778513333965650804995920817492573436843 * (4781911465113556057325568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))) = N3.frac (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229) (26150781655407498030239443326069022987947656222275026054199390704185361299721637008296554952180108456282416006508118655763365349372620600568357148761343683198976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26150781655407498030239443326069022987947656222275026054199390704185361299721637008296554952180108456282416006508118655763365349372620600568357148761343683198976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * (13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 : Int) = (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * 1 * 26150781655407498030239443326069022987947656222275026054199390704185361299721637008296554952180108456282416006508118655763365349372620600568357148761343683198976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2)))) = N3.frac (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229) (13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G013082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G013082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G013082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271820196367 : Int) * 1099511627776 - (1087280785467 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G013082P06LogUp - q11EdgeS000G013082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087280785467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087280785467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087280785467 : Int) = (1 : Int) * 1099511627776 * (1087280785467 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082P06LogUp - q11EdgeS000G013082P06LogDown) / q11EdgeS000G013082P06LogDown) = N3.frac (1) (1087280785467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30281101931722667719345671232565486785459679423905639121101482512884739017137658501707632745451520922372862606169987947718565752198769608 : Int) * 13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 - (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * 2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965) * (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 : Int) = (-8044530472420937473020251936569946227315367302856416400675496177084897382960309881393837367682345384434477237878810232226061985535523241116229711409037619048003 : Int) * 2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 * 13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) = N3.frac (-8044530472420937473020251936569946227315367302856416400675496177084897382960309881393837367682345384434477237878810232226061985535523241116229711409037619048003) (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (68583154251452083190115422388734639374595694171196290635155033527860396932825567028823400610442445997978824632546736052846197806143480922282201918691344384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8044530472420937473020251936569946227315367302856416400675496177084897382960309881393837367682345384434477237878810232226061985535523241116229711409037619048003 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840) * (68583154251452083190115422388734639374595694171196290635155033527860396932825567028823400610442445997978824632546736052846197806143480922282201918691344384000000000000000000000 : Int) = (46771033793392309405168848339881634055849305546252320849793450189644782803434929954149975258425857641025924105465057627020010683047831000506962456333202766549753590325665342253 : Int) * 719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogK : Rat) * L2.lo)) = N3.frac (46771033793392309405168848339881634055849305546252320849793450189644782803434929954149975258425857641025924105465057627020010683047831000506962456333202766549753590325665342253) (68583154251452083190115422388734639374595694171196290635155033527860396932825567028823400610442445997978824632546736052846197806143480922282201918691344384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30281101931722667719345671232565486785459679423905639121101482512884739017137658501707632745451520922372862606169987947718565752198769608 : Int) * 13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 + (137066956504788461569222462516343369395281078985157340480306621087677012803006983436601730251462009838179575640429908801631224710229 : Int) * 2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965) * (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 : Int) = (-8044530472420937473020251921492581011788636530241945523877725543603978694593002428560109048037873976103709059852619904565240903335769920668939743229602900922813 : Int) * 2707000540236751375412814415592523262020754373388353095460674391948868028711753549731376323650583731935307811462445584197610574176261865965 * 13075390827703749015119721663034511493973828111137513027099695352092680649860818504148277476090054228141208003254059327881682674686310300284178574380671841599488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) = N3.frac (-8044530472420937473020251921492581011788636530241945523877725543603978694593002428560109048037873976103709059852619904565240903335769920668939743229602900922813) (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087280785467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (239715498507902065277194897155632710722853515370854405496827748121699145247448339242718420394984327515922146726324421011164182369249022171876607196978983762657280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8044530472420937473020251921492581011788636530241945523877725543603978694593002428560109048037873976103709059852619904565240903335769920668939743229602900922813 : Int) * 1087280785467 + (1 : Int) * 719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840) * (239715498507902065277194897155632710722853515370854405496827748121699145247448339242718420394984327515922146726324421011164182369249022171876607196978983762657280 : Int) = (-2681510157253173337644808278334686230443802294720679248686671550935414052472747556541557501214958603208060062487704773632214993306372339092439790366459316378431 : Int) * 719146495523706195831584691466898132168560546112563216490483244365097435742345017728155261184952982547766440178973263033492547107747066515629821590936951287971840 * 1087280785467 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogUp - q11EdgeS000G013082P06LogDown) / q11EdgeS000G013082P06LogDown)) = N3.frac (-2681510157253173337644808278334686230443802294720679248686671550935414052472747556541557501214958603208060062487704773632214993306372339092439790366459316378431) (239715498507902065277194897155632710722853515370854405496827748121699145247448339242718420394984327515922146726324421011164182369249022171876607196978983762657280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (239715498507902065277194897155632710722853515370854405496827748121699145247448339242718420394984327515922146726324421011164182369249022171876607196978983762657280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22861051417150694396705140796244879791531898057065430211718344509286798977608522342941133536814148665992941544182245350948732602047826974094067306230448128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2681510157253173337644808278334686230443802294720679248686671550935414052472747556541557501214958603208060062487704773632214993306372339092439790366459316378431 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 239715498507902065277194897155632710722853515370854405496827748121699145247448339242718420394984327515922146726324421011164182369249022171876607196978983762657280) * (22861051417150694396705140796244879791531898057065430211718344509286798977608522342941133536814148665992941544182245350948732602047826974094067306230448128000000000000000000000 : Int) = (15590344597818462363216027474895694632507259344572449132942015658409147140851923674652160226999007403389690598161123007360411665143044912934248909426938723812264888410065510129 : Int) * 239715498507902065277194897155632710722853515370854405496827748121699145247448339242718420394984327515922146726324421011164182369249022171876607196978983762657280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogUp - q11EdgeS000G013082P06LogDown) / q11EdgeS000G013082P06LogDown)) + ((q11EdgeS000G013082P06LogK : Rat) * L2.hi)) = N3.frac (15590344597818462363216027474895694632507259344572449132942015658409147140851923674652160226999007403389690598161123007360411665143044912934248909426938723812264888410065510129) (22861051417150694396705140796244879791531898057065430211718344509286798977608522342941133536814148665992941544182245350948732602047826974094067306230448128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68583154251452083190115422388734639374595694171196290635155033527860396932825567028823400610442445997978824632546736052846197806143480922282201918691344384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749824006495 : Int) * 68583154251452083190115422388734639374595694171196290635155033527860396932825567028823400610442445997978824632546736052846197806143480922282201918691344384000000000000000000000 ≤ (46771033793392309405168848339881634055849305546252320849793450189644782803434929954149975258425857641025924105465057627020010683047831000506962456333202766549753590325665342253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50688497910647949300300110665302311096953082839824476073174006218436427461444951289557401481100333667332406494017739213046082262326609880519020795888319310672546410824181219328 rfl
  have hInt115 : (46771033793392309405168848339881634055849305546252320849793450189644782803434929954149975258425857641025924105465057627020010683047831000506962456333202766549753590325665342253 : Int) * 1099511627776 < ((749824006495 : Int)+1) * 68583154251452083190115422388734639374595694171196290635155033527860396932825567028823400610442445997978824632546736052846197806143480922282201918691344384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17894656340804133889815311723432328277642611331371814561981027309423969471380615739265999129342112330646418138528996839800115543816871041763181122803025073327453589175818780671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogK : Rat) * L2.lo))) = N3.frac (749824006495) 1099511627776 := root129_rdn_cert (749824006495 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22861051417150694396705140796244879791531898057065430211718344509286798977608522342941133536814148665992941544182245350948732602047826974094067306230448128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749824006497 : Int)-1) * 22861051417150694396705140796244879791531898057065430211718344509286798977608522342941133536814148665992941544182245350948732602047826974094067306230448128000000000000000000000 < (15590344597818462363216027474895694632507259344572449132942015658409147140851923674652160226999007403389690598161123007360411665143044912934248909426938723812264888410065510129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17153330399099821854788823989929791555201495155504851746091066532616131079254468928708629163072634926083261105362384682011156179618267321965429160968420201042125624732605743103 rfl
  have hInt119 : (15590344597818462363216027474895694632507259344572449132942015658409147140851923674652160226999007403389690598161123007360411665143044912934248909426938723812264888410065510129 : Int) * 1099511627776 ≤ (749824006497 : Int) * 22861051417150694396705140796244879791531898057065430211718344509286798977608522342941133536814148665992941544182245350948732602047826974094067306230448128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5707721018050872541916316806315088236330402901560578465627277976670667898354053414232504373741513739909680438819860668937576422429559652128638145262027926957874375267394256896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogUp - q11EdgeS000G013082P06LogDown) / q11EdgeS000G013082P06LogDown)) + ((q11EdgeS000G013082P06LogK : Rat) * L2.hi))) = N3.frac (749824006497) 1099511627776 := root129_rup_cert (749824006497 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082P06LogPositive.lo = N3.frac (749824006495) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G013082P06LogPositive.hi = N3.frac (749824006497) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749824006495 : Int) * 1099511627776 = (749824006495 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogK : Rat) * L2.lo))) = q11EdgeS000G013082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749824006497 : Int) * 1099511627776 = (749824006497 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082P06LogY * q11EdgeS000G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P06LogY) * q11EdgeS000G013082P06LogP6) / ((1 : Rat) - (q11EdgeS000G013082P06LogY ^ 2))))) + ((q11EdgeS000G013082P06LogUp - q11EdgeS000G013082P06LogDown) / q11EdgeS000G013082P06LogDown)) + ((q11EdgeS000G013082P06LogK : Rat) * L2.hi))) = q11EdgeS000G013082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082P06LogValue : QI := ⟨((749824006495 : Rat) / 1099511627776), ((749824006497 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P06LogValue_exact : logI q11EdgeS000G013082P06LogArgument = q11EdgeS000G013082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P06LogArgument q11EdgeS000G013082P06LogK q11EdgeS000G013082P06LogPositive q11EdgeS000G013082P06LogValue q11EdgeS000G013082P06LogK_exact q11EdgeS000G013082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06LogArgument = N3.frac (309090056547124917327409664281480680561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (309090056547124917327409664281480680561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309090056547124917327409664281480680560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P06LogPositive.lo = N3.frac (749824006495) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082P06LogPositive.hi = N3.frac (749824006497) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082P06LogValue.lo = N3.frac (749824006495) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082P06LogValue.hi = N3.frac (749824006497) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749824006495 : Int) * 1099511627776 = (749824006495 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082P06LogPositive.lo = q11EdgeS000G013082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749824006497 : Int) * 1099511627776 = (749824006497 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082P06LogPositive.hi = q11EdgeS000G013082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P06AtanMagnitude : Rat := ((5859486145080559027 : Rat) / 98801477500000000)
def q11EdgeS000G013082P06AtanReduced : Rat := ((98801477500000000 : Rat) / 5859486145080559027)
def q11EdgeS000G013082P06AtanRatio : Rat := ((98801477500000000 : Rat) / 5859486145080559027)
def q11EdgeS000G013082P06AtanDown : Rat := ((9269872021 : Rat) / 549755813888)
def q11EdgeS000G013082P06AtanUp : Rat := ((18539744043 : Rat) / 1099511627776)
def q11EdgeS000G013082P06AtanIndex : Nat := 0
theorem q11EdgeS000G013082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P06AtanArgument = q11EdgeS000G013082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P06AtanArgument = N3.frac (5859486145080559027) (98801477500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (0 : Int) * 98801477500000000 ≤ (5859486145080559027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5859486145080559027 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P06AtanMagnitude = N3.frac (5859486145080559027) (98801477500000000) := rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5859486145080559027 : Int) * 98801477500000000 = (5859486145080559027 : Int) * 98801477500000000 := rfl
  have hBridge11 : q11EdgeS000G013082P06AtanArgument = q11EdgeS000G013082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P06AtanMagnitude = q11EdgeS000G013082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P06AtanMagnitude = N3.frac (5859486145080559027) (98801477500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (1 : Int) * 98801477500000000 < (5859486145080559027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5760684667580559026 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 98801477500000000 * (5859486145080559027 : Int) = (98801477500000000 : Int) * 1 * (5859486145080559027 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P06AtanMagnitude) = N3.frac (98801477500000000) (5859486145080559027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P06AtanReduced = N3.frac (98801477500000000) (5859486145080559027) := rfl
  have hInt14 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (98801477500000000 : Int) * 5859486145080559027 = (98801477500000000 : Int) * 5859486145080559027 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P06AtanMagnitude) = q11EdgeS000G013082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P06AtanIndex_exact : atIdx q11EdgeS000G013082P06AtanReduced = q11EdgeS000G013082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P06AtanReduced = N3.frac (98801477500000000) (5859486145080559027) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5859486145080559027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5859486145080559026 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (98801477500000000 : Int) * 8 < (1 : Int) * 5859486145080559027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069074325080559026 rfl
  have hBridge13 : q11EdgeS000G013082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P06AtanIndex]
theorem q11EdgeS000G013082P06AtanRatio_exact : (q11EdgeS000G013082P06AtanReduced - (q11EdgeS000G013082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P06AtanReduced * ((q11EdgeS000G013082P06AtanIndex : Rat) / 4)) = q11EdgeS000G013082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P06AtanReduced = N3.frac (98801477500000000) (5859486145080559027) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((98801477500000000 : Int) * 1 - (0 : Int) * 5859486145080559027) * (5859486145080559027 : Int) = (98801477500000000 : Int) * 5859486145080559027 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P06AtanReduced - ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (98801477500000000) (5859486145080559027) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98801477500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5859486145080559027 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P06AtanReduced * ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P06AtanReduced * ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (98801477500000000 : Int) * 1 * (5859486145080559027 : Int) = (98801477500000000 : Int) * 5859486145080559027 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P06AtanReduced - ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P06AtanReduced * ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (98801477500000000) (5859486145080559027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P06AtanRatio = N3.frac (98801477500000000) (5859486145080559027) := rfl
  have hInt35 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5859486145080559027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (98801477500000000 : Int) * 5859486145080559027 = (98801477500000000 : Int) * 5859486145080559027 := rfl
  have hBridge38 : ((q11EdgeS000G013082P06AtanReduced - ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P06AtanReduced * ((q11EdgeS000G013082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P06AtanDown_exact : rdn q11EdgeS000G013082P06AtanRatio = q11EdgeS000G013082P06AtanDown := by
  have hBridge1 : q11EdgeS000G013082P06AtanRatio = N3.frac (98801477500000000) (5859486145080559027) := rfl
  have hInt2 : 0 < (5859486145080559027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18539744042 : Int) * 5859486145080559027 ≤ (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5259997209147432866 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 < ((18539744042 : Int)+1) * 5859486145080559027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599488935933126160 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P06AtanRatio) = N3.frac (18539744042) 1099511627776 := root129_rdn_cert (18539744042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18539744042 : Int) * 549755813888 = (9269872021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P06AtanRatio) = q11EdgeS000G013082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P06AtanUp_exact : rup q11EdgeS000G013082P06AtanRatio = q11EdgeS000G013082P06AtanUp := by
  have hBridge1 : q11EdgeS000G013082P06AtanRatio = N3.frac (98801477500000000) (5859486145080559027) := rfl
  have hInt2 : 0 < (5859486145080559027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18539744043 : Int)-1) * 5859486145080559027 < (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5259997209147432865 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 ≤ (18539744043 : Int) * 5859486145080559027 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599488935933126161 rfl
  have hBridge5 : (rup q11EdgeS000G013082P06AtanRatio) = N3.frac (18539744043) 1099511627776 := root129_rup_cert (18539744043 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P06AtanUp = N3.frac (18539744043) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18539744043 : Int) * 1099511627776 = (18539744043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P06AtanRatio) = q11EdgeS000G013082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P06AtanH0 : Rat := ((8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G013082P06AtanH1 : Rat := ((9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G013082P06AtanH2 : Rat := ((19127756365735026762010783231274065460981671467931355513825149077499331917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G013082P06AtanH3 : Rat := ((9041042086242730051888801649123572598141299529359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G013082P06AtanH4 : Rat := ((3323772629194658762822015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G013082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P06AtanP1 : Rat := ((85930527285718624441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G013082P06AtanP2 : Rat := ((7384055519601633025495553166457202562481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G013082P06AtanP3 : Rat := ((634515784306389341797989420092052672222276574935971676198121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G013082P06AtanP4 : Rat := ((54524275916559342686008176434839397443991064327470150980940578912831192708875361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G013082P06AtanP5 : Rat := ((4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G013082P06AtanP6 : Rat := ((402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G013082P06AtanH6_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 6 0 = q11EdgeS000G013082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P06AtanH5_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 5 1 = q11EdgeS000G013082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-85930527285718624441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH6)) = q11EdgeS000G013082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P06AtanDown ^ 2) 5 0 q11EdgeS000G013082P06AtanH6 q11EdgeS000G013082P06AtanH5 q11EdgeS000G013082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ac710f216478b1ab : q11EdgeS000G013082P06AtanH4 = N3.frac (3323772629194658762822015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanH4_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 4 2 = q11EdgeS000G013082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH4 = N3.frac (3323772629194658762822015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac710f216478b1ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-85930527285718624441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-85930527285718624441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH5) = N3.frac (-85930527285718624441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-85930527285718624441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323772629194658762822015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH5)) = N3.frac (3323772629194658762822015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323772629194658762822015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323772629194658762822015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH5)) = q11EdgeS000G013082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P06AtanDown ^ 2) 4 1 q11EdgeS000G013082P06AtanH5 q11EdgeS000G013082P06AtanH4 q11EdgeS000G013082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b888a16e174f8908 : q11EdgeS000G013082P06AtanH3 = N3.frac (9041042086242730051888801649123572598141299529359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanH3_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 3 3 = q11EdgeS000G013082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH3 = N3.frac (9041042086242730051888801649123572598141299529359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b888a16e174f8908
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P06AtanH4 = N3.frac (3323772629194658762822015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac710f216478b1ab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-85930527285718624441 : Int) * (3323772629194658762822015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-285613534604536356642607615489797997111868615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH4) = N3.frac (-285613534604536356642607615489797997111868615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-285613534604536356642607615489797997111868615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041042086242730051888801649123572598141299529359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH4)) = N3.frac (9041042086242730051888801649123572598141299529359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041042086242730051888801649123572598141299529359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041042086242730051888801649123572598141299529359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH4)) = q11EdgeS000G013082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P06AtanDown ^ 2) 3 2 q11EdgeS000G013082P06AtanH4 q11EdgeS000G013082P06AtanH3 q11EdgeS000G013082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c94b1dd95a716ced : q11EdgeS000G013082P06AtanH2 = N3.frac (19127756365735026762010783231274065460981671467931355513825149077499331917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanH2_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 2 4 = q11EdgeS000G013082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH2 = N3.frac (19127756365735026762010783231274065460981671467931355513825149077499331917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c94b1dd95a716ced
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P06AtanH3 = N3.frac (9041042086242730051888801649123572598141299529359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b888a16e174f8908
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-85930527285718624441 : Int) * (9041042086242730051888801649123572598141299529359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-776901513683211351672003791569818642560520584991203417073614174463319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH3) = N3.frac (-776901513683211351672003791569818642560520584991203417073614174463319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-776901513683211351672003791569818642560520584991203417073614174463319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127756365735026762010783231274065460981671467931355513825149077499331917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH3)) = N3.frac (19127756365735026762010783231274065460981671467931355513825149077499331917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127756365735026762010783231274065460981671467931355513825149077499331917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127756365735026762010783231274065460981671467931355513825149077499331917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH3)) = q11EdgeS000G013082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P06AtanDown ^ 2) 2 3 q11EdgeS000G013082P06AtanH3 q11EdgeS000G013082P06AtanH2 q11EdgeS000G013082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7da970d36fc305ee : q11EdgeS000G013082P06AtanH1 = N3.frac (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanH1_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 1 5 = q11EdgeS000G013082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH1 = N3.frac (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7da970d36fc305ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P06AtanH2 = N3.frac (19127756365735026762010783231274065460981671467931355513825149077499331917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c94b1dd95a716ced
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-85930527285718624441 : Int) * (19127756365735026762010783231274065460981671467931355513825149077499331917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1643658190300371829479083335080186586543308121969676708457674987305743786390599478421727583397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH2) = N3.frac (-1643658190300371829479083335080186586543308121969676708457674987305743786390599478421727583397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1643658190300371829479083335080186586543308121969676708457674987305743786390599478421727583397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH2)) = N3.frac (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH2)) = q11EdgeS000G013082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P06AtanDown ^ 2) 1 4 q11EdgeS000G013082P06AtanH2 q11EdgeS000G013082P06AtanH1 q11EdgeS000G013082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_83546d1bbbf65342 : q11EdgeS000G013082P06AtanH0 = N3.frac (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanH0_exact : hsum (-q11EdgeS000G013082P06AtanDown ^ 2) 0 6 = q11EdgeS000G013082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge8 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (-85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P06AtanH0 = N3.frac (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83546d1bbbf65342
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P06AtanH1 = N3.frac (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7da970d36fc305ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-85930527285718624441 : Int) * (9635329101530993163976185255047078767968627486104334812701046454054349659637983757070489250587483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-827968910265987726339642808355674893496692977627003924612321599740623921508612065667108374555698770346273593892472003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH1) = N3.frac (-827968910265987726339642808355674893496692977627003924612321599740623921508612065667108374555698770346273593892472003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-827968910265987726339642808355674893496692977627003924612321599740623921508612065667108374555698770346273593892472003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH1)) = N3.frac (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P06AtanDown ^ 2)) * q11EdgeS000G013082P06AtanH1)) = q11EdgeS000G013082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P06AtanDown ^ 2) 0 5 q11EdgeS000G013082P06AtanH1 q11EdgeS000G013082P06AtanH0 q11EdgeS000G013082P06AtanH1_exact hBridge33
theorem q11EdgeS000G013082P06AtanP0_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cab3856d0acea24 : q11EdgeS000G013082P06AtanP1 = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanP1_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP1 = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5cab3856d0acea24
  have hBridge2 : q11EdgeS000G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge10 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (85930527285718624441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06AtanP0 * (q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85930527285718624441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (85930527285718624441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P06AtanP0 * (q11EdgeS000G013082P06AtanDown ^ 2)) = q11EdgeS000G013082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06AtanDown ^ 2) 0 q11EdgeS000G013082P06AtanP0 q11EdgeS000G013082P06AtanP1 q11EdgeS000G013082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63e0d1b3be2379fc : q11EdgeS000G013082P06AtanP2 = N3.frac (7384055519601633025495553166457202562481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanP2_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP2 = N3.frac (7384055519601633025495553166457202562481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63e0d1b3be2379fc
  have hBridge2 : q11EdgeS000G013082P06AtanP1 = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5cab3856d0acea24
  have hBridge3 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge10 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85930527285718624441 : Int) * (85930527285718624441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7384055519601633025495553166457202562481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06AtanP1 * (q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (7384055519601633025495553166457202562481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7384055519601633025495553166457202562481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7384055519601633025495553166457202562481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P06AtanP1 * (q11EdgeS000G013082P06AtanDown ^ 2)) = q11EdgeS000G013082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06AtanDown ^ 2) 1 q11EdgeS000G013082P06AtanP1 q11EdgeS000G013082P06AtanP2 q11EdgeS000G013082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_769cd71302e5b9ab : q11EdgeS000G013082P06AtanP3 = N3.frac (634515784306389341797989420092052672222276574935971676198121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanP3_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP3 = N3.frac (634515784306389341797989420092052672222276574935971676198121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_769cd71302e5b9ab
  have hBridge2 : q11EdgeS000G013082P06AtanP2 = N3.frac (7384055519601633025495553166457202562481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63e0d1b3be2379fc
  have hBridge3 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge10 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7384055519601633025495553166457202562481 : Int) * (85930527285718624441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (634515784306389341797989420092052672222276574935971676198121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06AtanP2 * (q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (634515784306389341797989420092052672222276574935971676198121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634515784306389341797989420092052672222276574935971676198121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (634515784306389341797989420092052672222276574935971676198121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P06AtanP2 * (q11EdgeS000G013082P06AtanDown ^ 2)) = q11EdgeS000G013082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06AtanDown ^ 2) 2 q11EdgeS000G013082P06AtanP2 q11EdgeS000G013082P06AtanP3 q11EdgeS000G013082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_694c64005ae55165 : q11EdgeS000G013082P06AtanP4 = N3.frac (54524275916559342686008176434839397443991064327470150980940578912831192708875361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanP4_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP4 = N3.frac (54524275916559342686008176434839397443991064327470150980940578912831192708875361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_694c64005ae55165
  have hBridge2 : q11EdgeS000G013082P06AtanP3 = N3.frac (634515784306389341797989420092052672222276574935971676198121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_769cd71302e5b9ab
  have hBridge3 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge10 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634515784306389341797989420092052672222276574935971676198121 : Int) * (85930527285718624441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (54524275916559342686008176434839397443991064327470150980940578912831192708875361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06AtanP3 * (q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (54524275916559342686008176434839397443991064327470150980940578912831192708875361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54524275916559342686008176434839397443991064327470150980940578912831192708875361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (54524275916559342686008176434839397443991064327470150980940578912831192708875361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P06AtanP3 * (q11EdgeS000G013082P06AtanDown ^ 2)) = q11EdgeS000G013082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06AtanDown ^ 2) 3 q11EdgeS000G013082P06AtanP3 q11EdgeS000G013082P06AtanP4 q11EdgeS000G013082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_28fd08351ae3ddd2 : q11EdgeS000G013082P06AtanP5 = N3.frac (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanP5_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP5 = N3.frac (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_28fd08351ae3ddd2
  have hBridge2 : q11EdgeS000G013082P06AtanP4 = N3.frac (54524275916559342686008176434839397443991064327470150980940578912831192708875361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_694c64005ae55165
  have hBridge3 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge10 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54524275916559342686008176434839397443991064327470150980940578912831192708875361 : Int) * (85930527285718624441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06AtanP4 * (q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P06AtanP4 * (q11EdgeS000G013082P06AtanDown ^ 2)) = q11EdgeS000G013082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06AtanDown ^ 2) 4 q11EdgeS000G013082P06AtanP4 q11EdgeS000G013082P06AtanP5 q11EdgeS000G013082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ed7f3eb965b4a08 : q11EdgeS000G013082P06AtanP6 = N3.frac (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanP6_exact : (q11EdgeS000G013082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P06AtanP6 = N3.frac (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ed7f3eb965b4a08
  have hBridge2 : q11EdgeS000G013082P06AtanP5 = N3.frac (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_28fd08351ae3ddd2
  have hBridge3 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269872021 : Int) * (9269872021 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85930527285718624441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P06AtanDown ^ 2) = (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanDown) := pow_two q11EdgeS000G013082P06AtanDown
  have hBridge10 : (q11EdgeS000G013082P06AtanDown ^ 2) = N3.frac (85930527285718624441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4685299779381953457303158013148120930965749247400828891302107209425600466844556973662503717037298201 : Int) * (85930527285718624441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P06AtanP5 * (q11EdgeS000G013082P06AtanDown ^ 2)) = N3.frac (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P06AtanP5 * (q11EdgeS000G013082P06AtanDown ^ 2)) = q11EdgeS000G013082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P06AtanDown ^ 2) 5 q11EdgeS000G013082P06AtanP5 q11EdgeS000G013082P06AtanP6 q11EdgeS000G013082P06AtanP5_exact hBridge19
def q11EdgeS000G013082P06AtanSeries : QI := ⟨((318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Rat) / (45045 * 2 ^ 507)), ((318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G013082P06AtanShifted : QI := ⟨((318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Rat) / (45045 * 2 ^ 507)), ((318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G013082P06AtanPositive : QI := ⟨((559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G013082P06AtanValue : QI := ⟨((1708570838911 : Rat) / 1099511627776), ((1708570838913 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_923e5fdf855a0604 : q11EdgeS000G013082P06AtanSeries.lo = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87dc6163a56ed1ea : q11EdgeS000G013082P06AtanSeries.hi = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanSeries_exact : atser q11EdgeS000G013082P06AtanRatio = q11EdgeS000G013082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P06AtanRatio q11EdgeS000G013082P06AtanDown q11EdgeS000G013082P06AtanUp q11EdgeS000G013082P06AtanH0 q11EdgeS000G013082P06AtanP6 q11EdgeS000G013082P06AtanSeries
    q11EdgeS000G013082P06AtanDown_exact q11EdgeS000G013082P06AtanUp_exact q11EdgeS000G013082P06AtanH0_exact q11EdgeS000G013082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06AtanDown = N3.frac (9269872021) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082P06AtanUp = N3.frac (18539744043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P06AtanH0 = N3.frac (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83546d1bbbf65342
  have hBridge7 : q11EdgeS000G013082P06AtanP6 = N3.frac (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ed7f3eb965b4a08
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9269872021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9269872021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9269872021 : Int) * (8736960925202173722388660289799492122520986287640790449159601223725790636125712813121560576308723193734931549536547044157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (80990509629101903957552063308086063726567194773126021482988610347333067993925537045036756058180868591837204461399012961581225831297 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanH0) = N3.frac (80990509629101903957552063308086063726567194773126021482988610347333067993925537045036756058180868591837204461399012961581225831297) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9269872021 : Int) * (402610280533952402934264881794233493699565156158460803518711614102490396649190482945618310827378340880028264880843930641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) = N3.frac (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) / (13 : Rat)) = N3.frac (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((80990509629101903957552063308086063726567194773126021482988610347333067993925537045036756058180868591837204461399012961581225831297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanH0) - ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) / (13 : Rat))) = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((80990509629101903957552063308086063726567194773126021482988610347333067993925537045036756058180868591837204461399012961581225831297 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3732145774888646320506060329947237342386678820939811644963283141536424754319523010157064844083995842905174530308112051516670495461 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (318212434261697740598321969424249540429223501863276032970372178704367847862822387841988940414998183565898252080600807676988127828258566486502402385056740749 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanH0) + ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) / (13 : Rat))) = N3.frac (318212434261697740598321969424249540429223501863276032970372178704367847862822387841988940414998183565898252080600807676988127828258566486502402385056740749) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18539744043 : Int) * 549755813888 - (9269872021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G013082P06AtanUp - q11EdgeS000G013082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((318212434261697740598321969424249540429223501863276032970372178704367847862822387841988940414998183565898252080600807676988127828258566486502402385056740749 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanH0) + ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P06AtanUp - q11EdgeS000G013082P06AtanDown)) = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P06AtanSeries.lo = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_923e5fdf855a0604
  have hBridge52 : q11EdgeS000G013082P06AtanSeries.hi = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87dc6163a56ed1ea
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanH0) - ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) / (13 : Rat))) = q11EdgeS000G013082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanH0) + ((q11EdgeS000G013082P06AtanDown * q11EdgeS000G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P06AtanUp - q11EdgeS000G013082P06AtanDown)) = q11EdgeS000G013082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_50983bf725ebdac7 : q11EdgeS000G013082P06AtanShifted.lo = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff6774d2f27ed6c9 : q11EdgeS000G013082P06AtanShifted.hi = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanShifted_exact : atanS q11EdgeS000G013082P06AtanReduced = q11EdgeS000G013082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P06AtanReduced q11EdgeS000G013082P06AtanRatio q11EdgeS000G013082P06AtanIndex q11EdgeS000G013082P06AtanSeries q11EdgeS000G013082P06AtanShifted
    q11EdgeS000G013082P06AtanIndex_exact q11EdgeS000G013082P06AtanRatio_exact q11EdgeS000G013082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06AtanSeries.lo = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_923e5fdf855a0604
  have hBridge5 : q11EdgeS000G013082P06AtanSeries.hi = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87dc6163a56ed1ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P06AtanSeries.lo) = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P06AtanSeries.hi) = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P06AtanShifted.lo = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50983bf725ebdac7
  have hBridge17 : q11EdgeS000G013082P06AtanShifted.hi = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff6774d2f27ed6c9
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P06AtanSeries.lo) = q11EdgeS000G013082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P06AtanSeries.hi) = q11EdgeS000G013082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_43ba24e7a564a3ca : q11EdgeS000G013082P06AtanPositive.lo = N3.frac (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9589655b5109e6b3 : q11EdgeS000G013082P06AtanPositive.hi = N3.frac (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P06AtanPositive_exact : atanP q11EdgeS000G013082P06AtanMagnitude = q11EdgeS000G013082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P06AtanMagnitude q11EdgeS000G013082P06AtanReduced q11EdgeS000G013082P06AtanShifted q11EdgeS000G013082P06AtanPositive
    q11EdgeS000G013082P06AtanReduced_exact q11EdgeS000G013082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06AtanMagnitude = N3.frac (5859486145080559027) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (1 : Int) * 98801477500000000 < (5859486145080559027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5760684667580559026 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P06AtanShifted.lo = N3.frac (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50983bf725ebdac7
  have hBridge24 : q11EdgeS000G013082P06AtanShifted.hi = N3.frac (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff6774d2f27ed6c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (318212434278863165824028008250248569630399426697558943533890687675370133659492904196375700956785193870157895127584987866485657287282669765857082659912922509 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P06AtanShifted.hi) = N3.frac (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (318212434261697740598296105654029562110222394865189498615589439020138734968122792289818092991450749271437863621231305585796794968763531269985391858523196019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P06AtanShifted.lo) = N3.frac (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P06AtanPositive.lo = N3.frac (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43ba24e7a564a3ca
  have hBridge46 : q11EdgeS000G013082P06AtanPositive.hi = N3.frac (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9589655b5109e6b3
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P06AtanShifted.hi) = q11EdgeS000G013082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P06AtanShifted.lo) = q11EdgeS000G013082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P06AtanValue_exact : atanI q11EdgeS000G013082P06AtanArgument = q11EdgeS000G013082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P06AtanArgument q11EdgeS000G013082P06AtanMagnitude q11EdgeS000G013082P06AtanPositive q11EdgeS000G013082P06AtanValue
    q11EdgeS000G013082P06AtanMagnitude_exact q11EdgeS000G013082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06AtanArgument = N3.frac (5859486145080559027) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (0 : Int) * 98801477500000000 ≤ (5859486145080559027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5859486145080559027 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P06AtanPositive.lo = N3.frac (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43ba24e7a564a3ca
  have hBridge10 : q11EdgeS000G013082P06AtanPositive.hi = N3.frac (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9589655b5109e6b3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708570838911 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41201179305662595574800023441761538171562646070170733241292038818598796602844810420073287869939208353975917333385820234415308643242416070307194017639505742201263275114496 rfl
  have hInt13 : (559393786967288454142405926426266888718400470259386197100877202805816265558184150908329771272641575165420311778062190494129328508399475333313670072035106773274625725882471 : Int) * 1099511627776 < ((1708570838911 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318783879123736111785415137431283393009098098470868948014261817811992870533504226017223834466047980998713757194265408766097853761809848407444718885835694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P06AtanPositive.lo) = N3.frac (1708570838911) 1099511627776 := root129_rdn_cert (1708570838911 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708570838913 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41201181285243785992976916670961851169651050842355017991609794335560340438788653835290245079209607824422028574141480142399863188939056344178269805168447210190240871350271 rfl
  have hInt17 : (559393786967615858647565301154529509687455899240485763281253720652347136089159989037356707421382830475603624162553132648944245965176966755413397955314902368620233434931097 : Int) * 1099511627776 ≤ (1708570838913 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318783877144154921367238244202083080011009693698684663263944062295031326697560382602006877256777581528267645953509748858113299216113208133573643098306752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G013082P06AtanPositive.hi) = N3.frac (1708570838913) 1099511627776 := root129_rup_cert (1708570838913 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P06AtanValue.lo = N3.frac (1708570838911) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082P06AtanValue.hi = N3.frac (1708570838913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708570838911 : Int) * 1099511627776 = (1708570838911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P06AtanPositive.lo) = q11EdgeS000G013082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708570838913 : Int) * 1099511627776 = (1708570838913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P06AtanPositive.hi) = q11EdgeS000G013082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P06 : EV := ⟨⟨((-978368411679 : Rat) / 1099511627776), ((-244592102919 : Rat) / 274877906944)⟩, ⟨((749824006495 : Rat) / 2199023255552), ((749824006497 : Rat) / 2199023255552)⟩, ⟨((1708570838911 : Rat) / 1099511627776), ((1708570838913 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082P06AtU_exact : edge q11EdgeS000G013082P06U q11EdgeS000G013082Y = q11EdgeS000G013082P06 := by
  refine q11Edge082_exact q11EdgeS000G013082P06U q11EdgeS000G013082Y q11EdgeS000G013082P06LogArgument q11EdgeS000G013082P06AtanArgument q11EdgeS000G013082P06LogValue q11EdgeS000G013082P06AtanValue q11EdgeS000G013082P06
    q11EdgeS000G013082P06LogArgument_exact q11EdgeS000G013082P06AtanArgument_exact q11EdgeS000G013082P06LogValue_exact q11EdgeS000G013082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P06U = N3.frac (17578458435241677081) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (17578458435241677081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17578458435241677081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P06LogValue.lo = N3.frac (749824006495) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082P06LogValue.hi = N3.frac (749824006497) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749824006495 : Int) * (2199023255552 : Int) = (749824006495 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) = N3.frac (749824006495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749824006497 : Int) * (2199023255552 : Int) = (749824006497 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) = N3.frac (749824006497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P06AtanValue.lo = N3.frac (1708570838911) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082P06AtanValue.hi = N3.frac (1708570838913) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749824006495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449199249057 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449199249057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17578458435241677081 : Int) * (-1449199249057 : Int) * (27490737952923292903344701440000 : Int) = (-25474688763931925690094487762617 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) - (1 : Rat))) = N3.frac (-25474688763931925690094487762617) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1708570838911 : Int) * (85908556102885290322952192 : Int) = (3165174811834149206296875 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.lo) = N3.frac (3165174811834149206296875) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25474688763931925690094487762617 : Int) * 85908556102885290322952192 + (3165174811834149206296875 : Int) * 27490737952923292903344701440000) * (27490737952923292903344701440000 : Int) = (-24461832824144997944079487762617 : Int) * 27490737952923292903344701440000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.lo)) = N3.frac (-24461832824144997944079487762617) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749824006497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449199249055 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449199249055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498147590584658580668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17578458435241677081 : Int) * (-1449199249055 : Int) * (5498147590584658580668940288000 : Int) = (-5094937752779353754644800881691 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5094937752779353754644800881691) (5498147590584658580668940288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1708570838913 : Int) * (85908556102885290322952192 : Int) = (3165174811837854261703125 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.hi) = N3.frac (3165174811837854261703125) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498147590584658580668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498147590584658580668940288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5094937752779353754644800881691 : Int) * 85908556102885290322952192 + (3165174811837854261703125 : Int) * 5498147590584658580668940288000) * (5498147590584658580668940288000 : Int) = (-4892366564821731081895800881691 : Int) * 5498147590584658580668940288000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.hi)) = N3.frac (-4892366564821731081895800881691) (5498147590584658580668940288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-978368411679 : Int) * 27490737952923292903344701440000 ≤ (-24461832824144997944079487762617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25112107824837002685974166110208 rfl
  have hInt80 : (-24461832824144997944079487762617 : Int) * 1099511627776 < ((-978368411679 : Int)+1) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378630128086290217370535329791 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.lo))) = N3.frac (-978368411679) 1099511627776 := root129_rdn_cert (-978368411679 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498147590584658580668940288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-978368411676 : Int)-1) * 5498147590584658580668940288000 < (-4892366564821731081895800881691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2017934259014694290067537526783 rfl
  have hInt84 : (-4892366564821731081895800881691 : Int) * 1099511627776 ≤ (-978368411676 : Int) * 5498147590584658580668940288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3480213331569964290601402761216 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.hi))) = N3.frac (-978368411676) 1099511627776 := root129_rup_cert (-978368411676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P06.g.lo = N3.frac (-978368411679) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-978368411679 : Int) * 1099511627776 = (-978368411679 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.lo))) = q11EdgeS000G013082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P06.g.hi = N3.frac (-244592102919) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-978368411676 : Int) * 274877906944 = (-244592102919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P06AtanValue.hi))) = q11EdgeS000G013082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P06.l.lo = N3.frac (749824006495) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749824006495 : Int) * 2199023255552 = (749824006495 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.lo) = q11EdgeS000G013082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P06.l.hi = N3.frac (749824006497) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749824006497 : Int) * 2199023255552 = (749824006497 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P06LogValue.hi) = q11EdgeS000G013082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P06.a.lo = N3.frac (1708570838911) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708570838911 : Int) * 1099511627776 = (1708570838911 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082P06AtanValue.lo = q11EdgeS000G013082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P06.a.hi = N3.frac (1708570838913) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708570838913 : Int) * 1099511627776 = (1708570838913 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082P06AtanValue.hi = q11EdgeS000G013082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P06_exact : edge (q11EdgeS000G013082X - pinnedEdge 6) q11EdgeS000G013082Y = q11EdgeS000G013082P06 := by
  rw [q11EdgeS000G013082P06U_exact]
  exact q11EdgeS000G013082P06AtU_exact

end Li2Lean.P0.Q11Data
end
