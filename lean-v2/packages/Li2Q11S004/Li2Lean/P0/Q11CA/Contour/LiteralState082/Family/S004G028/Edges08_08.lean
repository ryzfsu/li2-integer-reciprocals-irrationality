/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082P08U : Rat := ((4165639482148359515471 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082P08LogArgument : Rat := ((47620928925949535740097285397874789888351841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082P08AtanArgument : Rat := ((4165639482148359515471 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082P08U_exact : q11EdgeS004G028082X - pinnedEdge 8 = q11EdgeS004G028082P08U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (40 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (4165639482148359515471 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 8) = N3.frac (4165639482148359515471) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P08U = N3.frac (4165639482148359515471) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4165639482148359515471 : Int) * 6154378315848907645000 = (4165639482148359515471 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 8) = q11EdgeS004G028082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P08LogArgument_exact : q11EdgeS004G028082P08U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P08LogArgument := by
  have hBridge1 : q11EdgeS004G028082P08U = N3.frac (4165639482148359515471) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4165639482148359515471 : Int) * (4165639482148359515471 : Int) * (37876372454591236829372080539739446025000000 : Int) = (17352552295233252834374785397874789888351841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082P08U * q11EdgeS004G028082P08U) = N3.frac (17352552295233252834374785397874789888351841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08U ^ 2) = (q11EdgeS004G028082P08U * q11EdgeS004G028082P08U) := pow_two q11EdgeS004G028082P08U
  have hBridge8 : (q11EdgeS004G028082P08U ^ 2) = N3.frac (17352552295233252834374785397874789888351841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((17352552295233252834374785397874789888351841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (47620928925949535740097285397874789888351841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P08U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P08LogArgument = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47620928925949535740097285397874789888351841 : Int) * 37876372454591236829372080539739446025000000 = (47620928925949535740097285397874789888351841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P08U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P08AtanArgument_exact : q11EdgeS004G028082P08U / q11EdgeS004G028082Y = q11EdgeS004G028082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P08U = N3.frac (4165639482148359515471) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4165639482148359515471 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (4165639482148359515471 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P08U / q11EdgeS004G028082Y) = N3.frac (4165639482148359515471) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P08AtanArgument = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4165639482148359515471 : Int) * 5501670349150000000000 = (4165639482148359515471 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P08U / q11EdgeS004G028082Y) = q11EdgeS004G028082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P08LogK : Int := 0
def q11EdgeS004G028082P08LogDown : Rat := ((345596487245 : Rat) / 274877906944)
def q11EdgeS004G028082P08LogUp : Rat := ((1382385948981 : Rat) / 1099511627776)
def q11EdgeS004G028082P08LogY : Rat := ((70718580301 : Rat) / 620474394189)
theorem q11EdgeS004G028082P08LogK_exact : logRed q11EdgeS004G028082P08LogArgument = q11EdgeS004G028082P08LogK := by
  have hBridge1 : q11EdgeS004G028082P08LogArgument = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17205676247250217266709613270807437054489761 : Int) * 47620928925949535740097285397874789888351841 + (-21632226968817919375949121139766063125156220 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P08LogArgument.num = (47620928925949535740097285397874789888351841 : Int) ∧ q11EdgeS004G028082P08LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (17205676247250217266709613270807437054489761) (-21632226968817919375949121139766063125156220) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 47620928925949535740097285397874789888351841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (47620928925949535740097285397874789888351841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 47620928925949535740097285397874789888351841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75752744909182473658744161079478892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47620928925949535740097285397874789888351841 : Int) * 1 * (75752744909182473658744161079478892050000000 : Int) = (47620928925949535740097285397874789888351841 : Int) * 37876372454591236829372080539739446025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P08LogArgument / pow2z (1 : Int)) = N3.frac (47620928925949535740097285397874789888351841) (75752744909182473658744161079478892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (75752744909182473658744161079478892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75752744909182473658744161079478892049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (47620928925949535740097285397874789888351841 : Int) * 3 ≤ (4 : Int) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160148192858881287414684788124291198534944477 rfl
  have hBridge42 : (q11EdgeS004G028082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (75752744909182473658744161079478892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75752744909182473658744161079478892049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (47620928925949535740097285397874789888351841 : Int) * 3 < (2 : Int) * 75752744909182473658744161079478892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8642703040516340097196465965333414434944476 rfl
  have hBridge46 : (q11EdgeS004G028082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 47620928925949535740097285397874789888351841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G028082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G028082P08LogDown_exact : rdn (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK) = q11EdgeS004G028082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogArgument = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47620928925949535740097285397874789888351841 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (47620928925949535740097285397874789888351841 : Int) * 37876372454591236829372080539739446025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK) = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37876372454591236829372080539739446025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1382385948980 : Int) * 37876372454591236829372080539739446025000000 ≤ (47620928925949535740097285397874789888351841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15938525662405245971441345966604195216335616 rfl
  have hInt18 : (47620928925949535740097285397874789888351841 : Int) * 1099511627776 < ((1382385948980 : Int)+1) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21937846792185990857930734573135250808664383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK)) = N3.frac (1382385948980) 1099511627776 := root129_rdn_cert (1382385948980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P08LogDown = N3.frac (345596487245) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1382385948980 : Int) * 274877906944 = (345596487245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK)) = q11EdgeS004G028082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P08LogUp_exact : rup (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK) = q11EdgeS004G028082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogArgument = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47620928925949535740097285397874789888351841 : Int) * 1 * (37876372454591236829372080539739446025000000 : Int) = (47620928925949535740097285397874789888351841 : Int) * 37876372454591236829372080539739446025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK) = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37876372454591236829372080539739446025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1382385948981 : Int)-1) * 37876372454591236829372080539739446025000000 < (47620928925949535740097285397874789888351841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15938525662405245971441345966604195216335615 rfl
  have hInt18 : (47620928925949535740097285397874789888351841 : Int) * 1099511627776 ≤ (1382385948981 : Int) * 37876372454591236829372080539739446025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21937846792185990857930734573135250808664384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK)) = N3.frac (1382385948981) 1099511627776 := root129_rup_cert (1382385948981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P08LogUp = N3.frac (1382385948981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1382385948981 : Int) * 1099511627776 = (1382385948981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P08LogArgument / pow2z q11EdgeS004G028082P08LogK)) = q11EdgeS004G028082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P08LogY_exact : logCoordinate q11EdgeS004G028082P08LogDown = q11EdgeS004G028082P08LogY := by
  have hBridge1 : q11EdgeS004G028082P08LogDown = N3.frac (345596487245) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((345596487245 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (70718580301 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P08LogDown - (1 : Rat)) = N3.frac (70718580301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((345596487245 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (620474394189 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P08LogDown + (1 : Rat)) = N3.frac (620474394189) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70718580301 : Int) * 274877906944 * (620474394189 : Int) = (70718580301 : Int) * 274877906944 * (620474394189 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P08LogDown - (1 : Rat)) / (q11EdgeS004G028082P08LogDown + (1 : Rat))) = N3.frac (70718580301) (620474394189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P08LogDown = ((q11EdgeS004G028082P08LogDown - (1 : Rat)) / (q11EdgeS004G028082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P08LogDown = N3.frac (70718580301) (620474394189) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt23 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70718580301 : Int) * 620474394189 = (70718580301 : Int) * 620474394189 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P08LogDown = q11EdgeS004G028082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P08LogH0 : Rat := ((363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148 : Rat) / 361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265)
def q11EdgeS004G028082P08LogH1 : Rat := ((315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083 : Rat) / 939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465)
def q11EdgeS004G028082P08LogH2 : Rat := ((492768923582822228459899354914198204445992052995938353265968449546348128 : Rat) / 2440964156404936053408273077662495123037959078187831020511995909498927665)
def q11EdgeS004G028082P08LogH3 : Rat := ((183002787298107095691966220799194950396599891119 : Rat) / 1268071291605847927829960790891857453472907433973)
def q11EdgeS004G028082P08LogH4 : Rat := ((52838065070177444369140 : Rat) / 470541468031808014071659)
def q11EdgeS004G028082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P08LogP1 : Rat := ((5001117599788985250601 : Rat) / 384988473844206556967721)
def q11EdgeS004G028082P08LogP2 : Rat := ((25011177246919140845886670579663922770861201 : Rat) / 148216124992891316239865546987359962094235933841)
def q11EdgeS004G028082P08LogP3 : Rat := ((125083838721009133762310102590948285582072470749103033971572831801 : Rat) / 57061499760115388261492097919383002876212030399196049830150553728546361)
def q11EdgeS004G028082P08LogP4 : Rat := ((625558987276805733737864595688153135384773944850954660146452054284278772807635207162401 : Rat) / 21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281)
def q11EdgeS004G028082P08LogP5 : Rat := ((3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001 : Rat) / 8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601)
def q11EdgeS004G028082P08LogP6 : Rat := ((15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601 : Rat) / 3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321)
theorem q11EdgeS004G028082P08LogH6_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 6 0 = q11EdgeS004G028082P08LogH6 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P08LogH5_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 5 1 = q11EdgeS004G028082P08LogH5 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5001117599788985250601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384988473844206556967721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH6)) = q11EdgeS004G028082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 5 0 q11EdgeS004G028082P08LogH6 q11EdgeS004G028082P08LogH5 q11EdgeS004G028082P08LogH6_exact hBridge32
theorem q11EdgeS004G028082P08LogH4_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 4 2 = q11EdgeS004G028082P08LogH4 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH4 = N3.frac (52838065070177444369140) (470541468031808014071659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4234873212286272126644931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5001117599788985250601 : Int) * (1 : Int) * (4234873212286272126644931 : Int) = (5001117599788985250601 : Int) * 384988473844206556967721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH5) = N3.frac (5001117599788985250601) (4234873212286272126644931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4234873212286272126644931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470541468031808014071659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4234873212286272126644931 + (5001117599788985250601 : Int) * 9) * (470541468031808014071659 : Int) = (52838065070177444369140 : Int) * 9 * 4234873212286272126644931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH5)) = N3.frac (52838065070177444369140) (470541468031808014071659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470541468031808014071659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470541468031808014071659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52838065070177444369140 : Int) * 470541468031808014071659 = (52838065070177444369140 : Int) * 470541468031808014071659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH5)) = q11EdgeS004G028082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 4 1 q11EdgeS004G028082P08LogH5 q11EdgeS004G028082P08LogH4 q11EdgeS004G028082P08LogH5_exact hBridge32
theorem q11EdgeS004G028082P08LogH3_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 3 3 = q11EdgeS004G028082P08LogH3 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH3 = N3.frac (183002787298107095691966220799194950396599891119) (1268071291605847927829960790891857453472907433973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P08LogH4 = N3.frac (52838065070177444369140) (470541468031808014071659) := rfl
  have hInt19 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470541468031808014071659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181153041657978275404280112984551064781843919139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5001117599788985250601 : Int) * (52838065070177444369140 : Int) * (181153041657978275404280112984551064781843919139 : Int) = (264249377161260041098015402091983659250853140 : Int) * 384988473844206556967721 * 470541468031808014071659 := rfl
  have hBridge23 : ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH4) = N3.frac (264249377161260041098015402091983659250853140) (181153041657978275404280112984551064781843919139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181153041657978275404280112984551064781843919139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1268071291605847927829960790891857453472907433973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181153041657978275404280112984551064781843919139 + (264249377161260041098015402091983659250853140 : Int) * 7) * (1268071291605847927829960790891857453472907433973 : Int) = (183002787298107095691966220799194950396599891119 : Int) * 7 * 181153041657978275404280112984551064781843919139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH4)) = N3.frac (183002787298107095691966220799194950396599891119) (1268071291605847927829960790891857453472907433973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1268071291605847927829960790891857453472907433973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268071291605847927829960790891857453472907433973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183002787298107095691966220799194950396599891119 : Int) * 1268071291605847927829960790891857453472907433973 = (183002787298107095691966220799194950396599891119 : Int) * 1268071291605847927829960790891857453472907433973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH4)) = q11EdgeS004G028082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 3 2 q11EdgeS004G028082P08LogH4 q11EdgeS004G028082P08LogH3 q11EdgeS004G028082P08LogH4_exact hBridge32
theorem q11EdgeS004G028082P08LogH2_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 2 4 = q11EdgeS004G028082P08LogH2 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH2 = N3.frac (492768923582822228459899354914198204445992052995938353265968449546348128) (2440964156404936053408273077662495123037959078187831020511995909498927665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P08LogH3 = N3.frac (183002787298107095691966220799194950396599891119) (1268071291605847927829960790891857453472907433973) := rfl
  have hInt19 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1268071291605847927829960790891857453472907433973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (488192831280987210681654615532499024607591815637566204102399181899785533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5001117599788985250601 : Int) * (183002787298107095691966220799194950396599891119 : Int) * (488192831280987210681654615532499024607591815637566204102399181899785533 : Int) = (915218460367003555648947876339835967680047471674429832713853529312519 : Int) * 384988473844206556967721 * 1268071291605847927829960790891857453472907433973 := rfl
  have hBridge23 : ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH3) = N3.frac (915218460367003555648947876339835967680047471674429832713853529312519) (488192831280987210681654615532499024607591815637566204102399181899785533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (488192831280987210681654615532499024607591815637566204102399181899785533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2440964156404936053408273077662495123037959078187831020511995909498927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 488192831280987210681654615532499024607591815637566204102399181899785533 + (915218460367003555648947876339835967680047471674429832713853529312519 : Int) * 5) * (2440964156404936053408273077662495123037959078187831020511995909498927665 : Int) = (492768923582822228459899354914198204445992052995938353265968449546348128 : Int) * 5 * 488192831280987210681654615532499024607591815637566204102399181899785533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH3)) = N3.frac (492768923582822228459899354914198204445992052995938353265968449546348128) (2440964156404936053408273077662495123037959078187831020511995909498927665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2440964156404936053408273077662495123037959078187831020511995909498927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2440964156404936053408273077662495123037959078187831020511995909498927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (492768923582822228459899354914198204445992052995938353265968449546348128 : Int) * 2440964156404936053408273077662495123037959078187831020511995909498927665 = (492768923582822228459899354914198204445992052995938353265968449546348128 : Int) * 2440964156404936053408273077662495123037959078187831020511995909498927665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH3)) = q11EdgeS004G028082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 2 3 q11EdgeS004G028082P08LogH3 q11EdgeS004G028082P08LogH2 q11EdgeS004G028082P08LogH3_exact hBridge32
theorem q11EdgeS004G028082P08LogH1_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 1 5 = q11EdgeS004G028082P08LogH1 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH1 = N3.frac (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083) (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P08LogH2 = N3.frac (492768923582822228459899354914198204445992052995938353265968449546348128) (2440964156404936053408273077662495123037959078187831020511995909498927665) := rfl
  have hInt19 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2440964156404936053408273077662495123037959078187831020511995909498927665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5001117599788985250601 : Int) * (492768923582822228459899354914198204445992052995938353265968449546348128 : Int) * (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) = (2464395336359125793500579344330410742045267812439933246340568835291682573091789574534467224928 : Int) * 384988473844206556967721 * 2440964156404936053408273077662495123037959078187831020511995909498927665 := rfl
  have hBridge23 : ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH2) = N3.frac (2464395336359125793500579344330410742045267812439933246340568835291682573091789574534467224928) (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 + (2464395336359125793500579344330410742045267812439933246340568835291682573091789574534467224928 : Int) * 3) * (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) = (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083 : Int) * 3 * 939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH2)) = N3.frac (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083) (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083 : Int) * 939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 = (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083 : Int) * 939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH2)) = q11EdgeS004G028082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 1 4 q11EdgeS004G028082P08LogH2 q11EdgeS004G028082P08LogH1 q11EdgeS004G028082P08LogH2_exact hBridge32
theorem q11EdgeS004G028082P08LogH0_exact : hsum (q11EdgeS004G028082P08LogY ^ 2) 0 6 = q11EdgeS004G028082P08LogH0 := by
  have hBridge1 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt2 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge6 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge8 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P08LogH0 = N3.frac (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148) (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P08LogH1 = N3.frac (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083) (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465) := rfl
  have hInt19 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5001117599788985250601 : Int) * (315712083763941608135009305739219012785249919720213201711755677975172283683382505674195640192083 : Int) * (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) = (1578913258577902715578613979983111166685844121482489630019665791067508908740910753474020185912392583404769233531191883 : Int) * 384988473844206556967721 * 939743065282747447024526179184665806129613955723319805396245327419641803330872148298983518901465 := rfl
  have hBridge23 : ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH1) = N3.frac (1578913258577902715578613979983111166685844121482489630019665791067508908740910753474020185912392583404769233531191883) (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 + (1578913258577902715578613979983111166685844121482489630019665791067508908740910753474020185912392583404769233531191883 : Int) * 1) * (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) = (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148 : Int) * 1 * 361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH1)) = N3.frac (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148) (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148 : Int) * 361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 = (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148 : Int) * 361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P08LogY ^ 2) * q11EdgeS004G028082P08LogH1)) = q11EdgeS004G028082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 0 5 q11EdgeS004G028082P08LogH1 q11EdgeS004G028082P08LogH0 q11EdgeS004G028082P08LogH1_exact hBridge32
theorem q11EdgeS004G028082P08LogP0_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P08LogP0 := by
  have hBridge1 : q11EdgeS004G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P08LogP1_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P08LogP1 := by
  have hBridge1 : q11EdgeS004G028082P08LogP1 = N3.frac (5001117599788985250601) (384988473844206556967721) := rfl
  have hBridge2 : q11EdgeS004G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt4 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge8 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge10 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5001117599788985250601 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 1 * 384988473844206556967721 := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogP0 * (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5001117599788985250601 : Int) * 384988473844206556967721 = (5001117599788985250601 : Int) * 384988473844206556967721 := rfl
  have hBridge19 : (q11EdgeS004G028082P08LogP0 * (q11EdgeS004G028082P08LogY ^ 2)) = q11EdgeS004G028082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 0 q11EdgeS004G028082P08LogP0 q11EdgeS004G028082P08LogP1 q11EdgeS004G028082P08LogP0_exact hBridge19
theorem q11EdgeS004G028082P08LogP2_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P08LogP2 := by
  have hBridge1 : q11EdgeS004G028082P08LogP2 = N3.frac (25011177246919140845886670579663922770861201) (148216124992891316239865546987359962094235933841) := rfl
  have hBridge2 : q11EdgeS004G028082P08LogP1 = N3.frac (5001117599788985250601) (384988473844206556967721) := rfl
  have hBridge3 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt4 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge8 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge10 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge9.trans hBridge8
  have hInt11 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148216124992891316239865546987359962094235933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5001117599788985250601 : Int) * (5001117599788985250601 : Int) * (148216124992891316239865546987359962094235933841 : Int) = (25011177246919140845886670579663922770861201 : Int) * 384988473844206556967721 * 384988473844206556967721 := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogP1 * (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (25011177246919140845886670579663922770861201) (148216124992891316239865546987359962094235933841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148216124992891316239865546987359962094235933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148216124992891316239865546987359962094235933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25011177246919140845886670579663922770861201 : Int) * 148216124992891316239865546987359962094235933841 = (25011177246919140845886670579663922770861201 : Int) * 148216124992891316239865546987359962094235933841 := rfl
  have hBridge19 : (q11EdgeS004G028082P08LogP1 * (q11EdgeS004G028082P08LogY ^ 2)) = q11EdgeS004G028082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 1 q11EdgeS004G028082P08LogP1 q11EdgeS004G028082P08LogP2 q11EdgeS004G028082P08LogP1_exact hBridge19
theorem q11EdgeS004G028082P08LogP3_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P08LogP3 := by
  have hBridge1 : q11EdgeS004G028082P08LogP3 = N3.frac (125083838721009133762310102590948285582072470749103033971572831801) (57061499760115388261492097919383002876212030399196049830150553728546361) := rfl
  have hBridge2 : q11EdgeS004G028082P08LogP2 = N3.frac (25011177246919140845886670579663922770861201) (148216124992891316239865546987359962094235933841) := rfl
  have hBridge3 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt4 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge8 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge10 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge9.trans hBridge8
  have hInt11 : (148216124992891316239865546987359962094235933841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57061499760115388261492097919383002876212030399196049830150553728546361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25011177246919140845886670579663922770861201 : Int) * (5001117599788985250601 : Int) * (57061499760115388261492097919383002876212030399196049830150553728546361 : Int) = (125083838721009133762310102590948285582072470749103033971572831801 : Int) * 148216124992891316239865546987359962094235933841 * 384988473844206556967721 := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogP2 * (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (125083838721009133762310102590948285582072470749103033971572831801) (57061499760115388261492097919383002876212030399196049830150553728546361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57061499760115388261492097919383002876212030399196049830150553728546361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57061499760115388261492097919383002876212030399196049830150553728546361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125083838721009133762310102590948285582072470749103033971572831801 : Int) * 57061499760115388261492097919383002876212030399196049830150553728546361 = (125083838721009133762310102590948285582072470749103033971572831801 : Int) * 57061499760115388261492097919383002876212030399196049830150553728546361 := rfl
  have hBridge19 : (q11EdgeS004G028082P08LogP2 * (q11EdgeS004G028082P08LogY ^ 2)) = q11EdgeS004G028082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 2 q11EdgeS004G028082P08LogP2 q11EdgeS004G028082P08LogP3 q11EdgeS004G028082P08LogP2_exact hBridge19
theorem q11EdgeS004G028082P08LogP4_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P08LogP4 := by
  have hBridge1 : q11EdgeS004G028082P08LogP4 = N3.frac (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401) (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281) := rfl
  have hBridge2 : q11EdgeS004G028082P08LogP3 = N3.frac (125083838721009133762310102590948285582072470749103033971572831801) (57061499760115388261492097919383002876212030399196049830150553728546361) := rfl
  have hBridge3 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt4 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge8 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge10 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge9.trans hBridge8
  have hInt11 : (57061499760115388261492097919383002876212030399196049830150553728546361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125083838721009133762310102590948285582072470749103033971572831801 : Int) * (5001117599788985250601 : Int) * (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 : Int) = (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401 : Int) * 57061499760115388261492097919383002876212030399196049830150553728546361 * 384988473844206556967721 := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogP3 * (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401) (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401 : Int) * 21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 = (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401 : Int) * 21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 := rfl
  have hBridge19 : (q11EdgeS004G028082P08LogP3 * (q11EdgeS004G028082P08LogY ^ 2)) = q11EdgeS004G028082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 3 q11EdgeS004G028082P08LogP3 q11EdgeS004G028082P08LogP4 q11EdgeS004G028082P08LogP3_exact hBridge19
theorem q11EdgeS004G028082P08LogP5_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P08LogP5 := by
  have hBridge1 : q11EdgeS004G028082P08LogP5 = N3.frac (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001) (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601) := rfl
  have hBridge2 : q11EdgeS004G028082P08LogP4 = N3.frac (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401) (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281) := rfl
  have hBridge3 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt4 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge8 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge10 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge9.trans hBridge8
  have hInt11 : (21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (625558987276805733737864595688153135384773944850954660146452054284278772807635207162401 : Int) * (5001117599788985250601 : Int) * (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 : Int) = (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001 : Int) * 21968019707908381878495417175745434429003962601324359087184955705913704493448959310885329013281 * 384988473844206556967721 := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogP4 * (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001) (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001 : Int) * 8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 = (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001 : Int) * 8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 := rfl
  have hBridge19 : (q11EdgeS004G028082P08LogP4 * (q11EdgeS004G028082P08LogY ^ 2)) = q11EdgeS004G028082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 4 q11EdgeS004G028082P08LogP4 q11EdgeS004G028082P08LogP5 q11EdgeS004G028082P08LogP4_exact hBridge19
theorem q11EdgeS004G028082P08LogP6_exact : (q11EdgeS004G028082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P08LogP6 := by
  have hBridge1 : q11EdgeS004G028082P08LogP6 = N3.frac (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601) (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321) := rfl
  have hBridge2 : q11EdgeS004G028082P08LogP5 = N3.frac (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001) (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601) := rfl
  have hBridge3 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hInt4 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge8 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge10 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge9.trans hBridge8
  have hInt11 : (8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3128494060976207053842841024563004939651445657799184534247451102220547181120900019370071300484416503089853001 : Int) * (5001117599788985250601 : Int) * (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 : Int) = (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601 : Int) * 8457434380727100244315197224922441253102626009595782111765991882208279454417823172835661622657206180431092748297302601 * 384988473844206556967721 := rfl
  have hBridge15 : (q11EdgeS004G028082P08LogP5 * (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601) (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601 : Int) * 3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 = (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601 : Int) * 3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 := rfl
  have hBridge19 : (q11EdgeS004G028082P08LogP5 * (q11EdgeS004G028082P08LogY ^ 2)) = q11EdgeS004G028082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08LogY ^ 2) 5 q11EdgeS004G028082P08LogP5 q11EdgeS004G028082P08LogP6 q11EdgeS004G028082P08LogP5_exact hBridge19
def q11EdgeS004G028082P08LogPositive : QI := ⟨((251727522851 : Rat) / 1099511627776), ((251727522855 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P08LogPositive_exact : logPos q11EdgeS004G028082P08LogArgument q11EdgeS004G028082P08LogK = q11EdgeS004G028082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P08LogArgument q11EdgeS004G028082P08LogK q11EdgeS004G028082P08LogDown q11EdgeS004G028082P08LogUp q11EdgeS004G028082P08LogY q11EdgeS004G028082P08LogH0 q11EdgeS004G028082P08LogP6 q11EdgeS004G028082P08LogPositive
    q11EdgeS004G028082P08LogDown_exact q11EdgeS004G028082P08LogUp_exact q11EdgeS004G028082P08LogY_exact q11EdgeS004G028082P08LogH0_exact q11EdgeS004G028082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P08LogDown = N3.frac (345596487245) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G028082P08LogUp = N3.frac (1382385948981) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P08LogY = N3.frac (70718580301) (620474394189) := rfl
  have hBridge7 : q11EdgeS004G028082P08LogH0 = N3.frac (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148) (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265) := rfl
  have hBridge8 : q11EdgeS004G028082P08LogP6 = N3.frac (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601) (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (345596487245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345596487244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (620474394189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620474394188 rfl
  have hInt15 : (0 : Int) * 620474394189 ≤ (70718580301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70718580301 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G028082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70718580301 : Int) * (363369161767459413166839828601665320327187067865302057744453762974421685569947790924777322932915101412957070132915803148 : Int) * (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) = (25696951245359137598797499129371945497885066252281100222221692374288260580014125804891424162375165435287763126060294968193746587548 : Int) * 620474394189 * 361790248508881510451261214621682209160501223743819568114434097183354176661206880171303302747002708829552300899384611265 := rfl
  have hBridge21 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0) = N3.frac (25696951245359137598797499129371945497885066252281100222221692374288260580014125804891424162375165435287763126060294968193746587548) (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25696951245359137598797499129371945497885066252281100222221692374288260580014125804891424162375165435287763126060294968193746587548 : Int) * (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) = (51393902490718275197594998258743890995770132504562200444443384748576521160028251609782848324750330870575526252120589936387493175096 : Int) * 1 * 224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) = N3.frac (51393902490718275197594998258743890995770132504562200444443384748576521160028251609782848324750330870575526252120589936387493175096) (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2020273782500672395792125478837562289111420216424464541437668957117420960441151368736452319944934805612817682917121247490033045269013626658286556907172669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70718580301 : Int) * (15645966709183423887944425725175893113849423853836130115984168828093795161744545718859121912598794058020637049009672359814236903601 : Int) * (2020273782500672395792125478837562289111420216424464541437668957117420960441151368736452319944934805612817682917121247490033045269013626658286556907172669 : Int) = (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * 620474394189 * 3256014754873648512110889639788429604705664970817625492460109061394176320896897550436124335716756920934839778191453504867516471355066126342321 := rfl
  have hBridge31 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) = N3.frac (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901) (2020273782500672395792125478837562289111420216424464541437668957117420960441151368736452319944934805612817682917121247490033045269013626658286556907172669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (620474394189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (70718580301 : Int) * (70718580301 : Int) * (384988473844206556967721 : Int) = (5001117599788985250601 : Int) * 620474394189 * 620474394189 := rfl
  have hBridge36 : (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) = N3.frac (5001117599788985250601) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G028082P08LogY ^ 2) = (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogY) := pow_two q11EdgeS004G028082P08LogY
  have hBridge38 : (q11EdgeS004G028082P08LogY ^ 2) = N3.frac (5001117599788985250601) (384988473844206556967721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 384988473844206556967721 - (5001117599788985250601 : Int) * 1) * (384988473844206556967721 : Int) = (379987356244417571717120 : Int) * 1 * 384988473844206556967721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2)) = N3.frac (379987356244417571717120) (384988473844206556967721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2020273782500672395792125478837562289111420216424464541437668957117420960441151368736452319944934805612817682917121247490033045269013626658286556907172669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (384988473844206556967721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1994029810391146291022857530331181146312947847774338558896793347457357048710098787079388849708587663078388858571196244791546972890663924512144781664583680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (379987356244417571717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * 384988473844206556967721 * (1994029810391146291022857530331181146312947847774338558896793347457357048710098787079388849708587663078388858571196244791546972890663924512144781664583680 : Int) = (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * 2020273782500672395792125478837562289111420216424464541437668957117420960441151368736452319944934805612817682917121247490033045269013626658286556907172669 * (379987356244417571717120 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))) = N3.frac (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901) (1994029810391146291022857530331181146312947847774338558896793347457357048710098787079388849708587663078388858571196244791546972890663924512144781664583680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1994029810391146291022857530331181146312947847774338558896793347457357048710098787079388849708587663078388858571196244791546972890663924512144781664583680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * (997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 : Int) = (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * 1 * 1994029810391146291022857530331181146312947847774338558896793347457357048710098787079388849708587663078388858571196244791546972890663924512144781664583680 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2)))) = N3.frac (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901) (997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G028082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G028082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G028082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G028082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1382385948981 : Int) * 274877906944 - (345596487245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G028082P08LogUp - q11EdgeS004G028082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1382385948980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345596487245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1382385948980 : Int) = (1 : Int) * 1099511627776 * (345596487245 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G028082P08LogUp - q11EdgeS004G028082P08LogDown) / q11EdgeS004G028082P08LogDown) = N3.frac (1) (1382385948980) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((51393902490718275197594998258743890995770132504562200444443384748576521160028251609782848324750330870575526252120589936387493175096 : Int) * 997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 - (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * 224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085) * (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) = (17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791 : Int) * 224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 * 997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) = N3.frac (17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791) (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G028082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791 : Int) * 1 + (0 : Int) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680) * (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) = (17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791 : Int) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogK : Rat) * L2.lo)) = N3.frac (17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791) (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15354029540011826440876002983550094826609698427862406903505308775421649275067760660511294142756125005703594210998211084894911691258112218743514818817294336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((51393902490718275197594998258743890995770132504562200444443384748576521160028251609782848324750330870575526252120589936387493175096 : Int) * 997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 + (1106460553110160676357719496471181554521153416030095254502310886914292117905676939667904583082466521187894074265566187303223277910344914563901 : Int) * 224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085) * (15354029540011826440876002983550094826609698427862406903505308775421649275067760660511294142756125005703594210998211084894911691258112218743514818817294336 : Int) = (3515225964232695953109111765090482708613070736017069200763540503222923846125630611709902946045145311846587843645555893149036753344295723318782712841635909 : Int) * 224481585267036015783229574153380577552941183070039589058727117476406834018885221671888133314521365296558425160636706517560139939085 * 997014905195573145511428765165590573156473923887169279448396673728678524355049393539694424854293831539194429285598122395773486445331962256072390832291840 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) = N3.frac (3515225964232695953109111765090482708613070736017069200763540503222923846125630611709902946045145311846587843645555893149036753344295723318782712841635909) (15354029540011826440876002983550094826609698427862406903505308775421649275067760660511294142756125005703594210998211084894911691258112218743514818817294336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15354029540011826440876002983550094826609698427862406903505308775421649275067760660511294142756125005703594210998211084894911691258112218743514818817294336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1382385948980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3515225964232695953109111765090482708613070736017069200763540503222923846125630611709902946045145311846587843645555893149036753344295723318782712841635909 : Int) * 1382385948980 + (1 : Int) * 15354029540011826440876002983550094826609698427862406903505308775421649275067760660511294142756125005703594210998211084894911691258112218743514818817294336) * (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) = (17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161 : Int) * 15354029540011826440876002983550094826609698427862406903505308775421649275067760660511294142756125005703594210998211084894911691258112218743514818817294336 * 1382385948980 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogUp - q11EdgeS004G028082P08LogDown) / q11EdgeS004G028082P08LogDown)) = N3.frac (17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161) (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G028082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161 : Int) * 1 + (0 : Int) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680) * (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Int) = (17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161 : Int) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogUp - q11EdgeS004G028082P08LogDown) / q11EdgeS004G028082P08LogDown)) + ((q11EdgeS004G028082P08LogK : Rat) * L2.hi)) = N3.frac (17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161) (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (251727522851 : Int) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 ≤ (17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41121913641842763400117394026696834741647454190436933411241635261946897175957171537575186983924373342203095720263331918729408120384547283872660856961499136 rfl
  have hInt114 : (17576129820993084840366594081293324740608791720689088377749067846921263354043352072392040481516869253438239373964843778308286573876782231795720447365338791 : Int) * 1099511627776 < ((251727522851 : Int)+1) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35648234058216368804262620891053639391401037948875101106284908615161349199381631764981283729856251686314875334727723505745150335906013809844913237124972543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogK : Rat) * L2.lo))) = N3.frac (251727522851) 1099511627776 := root129_rdn_cert (251727522851 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((251727522855 : Int)-1) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 < (17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59223528592860746380698753479525801158280212249706183263359233461663743238026468867038376624493433032951331660181529405837956237060944744465586957861257215 rfl
  have hInt118 : (17576129821219014291020665360055856727809283204666998911395790965470731944462045261002750637176934429801945401348277961724471983100810697597203046220835161 : Int) * 1099511627776 ≤ (251727522855 : Int) * 76770147700059132204380014917750474133048492139312034517526543877108246375338803302556470713780625028517971054991055424474558456290561093717574094086471680 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17546619107198385823681261438224672974768279889605851254167310415444503137312334435518094089287191995566639394809526018636602219229616349251987136225214464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogUp - q11EdgeS004G028082P08LogDown) / q11EdgeS004G028082P08LogDown)) + ((q11EdgeS004G028082P08LogK : Rat) * L2.hi))) = N3.frac (251727522855) 1099511627776 := root129_rup_cert (251727522855 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G028082P08LogPositive.lo = N3.frac (251727522851) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G028082P08LogPositive.hi = N3.frac (251727522855) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (251727522851 : Int) * 1099511627776 = (251727522851 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogK : Rat) * L2.lo))) = q11EdgeS004G028082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (251727522855 : Int) * 1099511627776 = (251727522855 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082P08LogY * q11EdgeS004G028082P08LogP6) / ((1 : Rat) - (q11EdgeS004G028082P08LogY ^ 2))))) + ((q11EdgeS004G028082P08LogUp - q11EdgeS004G028082P08LogDown) / q11EdgeS004G028082P08LogDown)) + ((q11EdgeS004G028082P08LogK : Rat) * L2.hi))) = q11EdgeS004G028082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G028082P08LogValue : QI := ⟨((251727522851 : Rat) / 1099511627776), ((251727522855 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P08LogValue_exact : logI q11EdgeS004G028082P08LogArgument = q11EdgeS004G028082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P08LogArgument q11EdgeS004G028082P08LogK q11EdgeS004G028082P08LogPositive q11EdgeS004G028082P08LogValue q11EdgeS004G028082P08LogK_exact q11EdgeS004G028082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P08LogArgument = N3.frac (47620928925949535740097285397874789888351841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (47620928925949535740097285397874789888351841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47620928925949535740097285397874789888351840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P08LogPositive.lo = N3.frac (251727522851) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P08LogPositive.hi = N3.frac (251727522855) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082P08LogValue.lo = N3.frac (251727522851) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P08LogValue.hi = N3.frac (251727522855) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (251727522851 : Int) * 1099511627776 = (251727522851 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P08LogPositive.lo = q11EdgeS004G028082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251727522855 : Int) * 1099511627776 = (251727522855 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082P08LogPositive.hi = q11EdgeS004G028082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P08AtanMagnitude : Rat := ((4165639482148359515471 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082P08AtanReduced : Rat := ((4165639482148359515471 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082P08AtanRatio : Rat := ((157546881143438061884 : Rat) / 34503599843045078546413)
def q11EdgeS004G028082P08AtanDown : Rat := ((5020479849 : Rat) / 1099511627776)
def q11EdgeS004G028082P08AtanUp : Rat := ((2510239925 : Rat) / 549755813888)
def q11EdgeS004G028082P08AtanIndex : Nat := 3
theorem q11EdgeS004G028082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P08AtanArgument = q11EdgeS004G028082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P08AtanArgument = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (4165639482148359515471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4165639482148359515471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P08AtanMagnitude = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4165639482148359515471 : Int) * 5501670349150000000000 = (4165639482148359515471 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P08AtanArgument = q11EdgeS004G028082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P08AtanMagnitude = q11EdgeS004G028082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P08AtanMagnitude = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (4165639482148359515471 : Int) * 1 ≤ (1 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1336030867001640484529 rfl
  have hBridge6 : q11EdgeS004G028082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P08AtanReduced = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4165639482148359515471 : Int) * 5501670349150000000000 = (4165639482148359515471 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P08AtanMagnitude = q11EdgeS004G028082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P08AtanIndex_exact : atIdx q11EdgeS004G028082P08AtanReduced = q11EdgeS004G028082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P08AtanReduced = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt12 : (1 : Int) * 5501670349150000000000 ≤ (4165639482148359515471 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27823445508036876123768 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt24 : (3 : Int) * 5501670349150000000000 ≤ (4165639482148359515471 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16820104809736876123768 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt36 : (5 : Int) * 5501670349150000000000 ≤ (4165639482148359515471 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5816764111436876123768 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P08AtanIndex]
theorem q11EdgeS004G028082P08AtanRatio_exact : (q11EdgeS004G028082P08AtanReduced - (q11EdgeS004G028082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P08AtanReduced * ((q11EdgeS004G028082P08AtanIndex : Rat) / 4)) = q11EdgeS004G028082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P08AtanReduced = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4165639482148359515471 : Int) * 4 - (3 : Int) * 5501670349150000000000) * (5501670349150000000000 : Int) = (39386720285859515471 : Int) * 5501670349150000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P08AtanReduced - ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (39386720285859515471) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22006681396600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4165639482148359515471 : Int) * (3 : Int) * (22006681396600000000000 : Int) = (12496918446445078546413 : Int) * 5501670349150000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P08AtanReduced * ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (12496918446445078546413) (22006681396600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22006681396600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22006681396600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 22006681396600000000000 + (12496918446445078546413 : Int) * 1) * (22006681396600000000000 : Int) = (34503599843045078546413 : Int) * 1 * 22006681396600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P08AtanReduced * ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34503599843045078546413) (22006681396600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22006681396600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34503599843045078546413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34503599843045078546413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (39386720285859515471 : Int) * 22006681396600000000000 * (34503599843045078546413 : Int) = (157546881143438061884 : Int) * 5501670349150000000000 * (34503599843045078546413 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P08AtanReduced - ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P08AtanReduced * ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (157546881143438061884) (34503599843045078546413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P08AtanRatio = N3.frac (157546881143438061884) (34503599843045078546413) := rfl
  have hInt35 : (34503599843045078546413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34503599843045078546413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (157546881143438061884 : Int) * 34503599843045078546413 = (157546881143438061884 : Int) * 34503599843045078546413 := rfl
  have hBridge38 : ((q11EdgeS004G028082P08AtanReduced - ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P08AtanReduced * ((q11EdgeS004G028082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P08AtanDown_exact : rdn q11EdgeS004G028082P08AtanRatio = q11EdgeS004G028082P08AtanDown := by
  have hBridge1 : q11EdgeS004G028082P08AtanRatio = N3.frac (157546881143438061884) (34503599843045078546413) := rfl
  have hInt2 : 0 < (34503599843045078546413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5020479849 : Int) * 34503599843045078546413 ≤ (157546881143438061884 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7086203922222783558347 rfl
  have hInt4 : (157546881143438061884 : Int) * 1099511627776 < ((5020479849 : Int)+1) * 34503599843045078546413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27417395920822294988065 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P08AtanRatio) = N3.frac (5020479849) 1099511627776 := root129_rdn_cert (5020479849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5020479849 : Int) * 1099511627776 = (5020479849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P08AtanRatio) = q11EdgeS004G028082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P08AtanUp_exact : rup q11EdgeS004G028082P08AtanRatio = q11EdgeS004G028082P08AtanUp := by
  have hBridge1 : q11EdgeS004G028082P08AtanRatio = N3.frac (157546881143438061884) (34503599843045078546413) := rfl
  have hInt2 : 0 < (34503599843045078546413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5020479850 : Int)-1) * 34503599843045078546413 < (157546881143438061884 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7086203922222783558346 rfl
  have hInt4 : (157546881143438061884 : Int) * 1099511627776 ≤ (5020479850 : Int) * 34503599843045078546413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27417395920822294988066 rfl
  have hBridge5 : (rup q11EdgeS004G028082P08AtanRatio) = N3.frac (5020479850) 1099511627776 := root129_rup_cert (5020479850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P08AtanUp = N3.frac (2510239925) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5020479850 : Int) * 549755813888 = (2510239925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P08AtanRatio) = q11EdgeS004G028082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P08AtanH0 : Rat := ((12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321 : Rat) / (5 * 2 ^ 400))
def q11EdgeS004G028082P08AtanH1 : Rat := ((10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077 : Rat) / (15 * 2 ^ 320))
def q11EdgeS004G028082P08AtanH2 : Rat := ((1766820752728454933323840625421914826353138306380078860606052400375596801 : Rat) / (5 * 2 ^ 240))
def q11EdgeS004G028082P08AtanH3 : Rat := ((1461477937882844590299885349276400360766682470165 : Rat) / (7 * 2 ^ 160))
def q11EdgeS004G028082P08AtanH4 : Rat := ((1208905197163608453291157 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G028082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P08AtanP1 : Rat := ((25205217914215062801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082P08AtanP2 : Rat := ((635303010103067920924846686236373965601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082P08AtanP3 : Rat := ((16012950811204600591690178229395934355007107709439628708401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082P08AtanP4 : Rat := ((403609914646018820806617163432758353057796297015695193381398348185942731291201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082P08AtanP5 : Rat := ((10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082P08AtanP6 : Rat := ((256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082P08AtanH6_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 6 0 = q11EdgeS004G028082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P08AtanH5_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 5 1 = q11EdgeS004G028082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25205217914215062801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH6)) = q11EdgeS004G028082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P08AtanDown ^ 2) 5 0 q11EdgeS004G028082P08AtanH6 q11EdgeS004G028082P08AtanH5 q11EdgeS004G028082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97a4acfcbef1cf04 : q11EdgeS004G028082P08AtanH4 = N3.frac (1208905197163608453291157) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanH4_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 4 2 = q11EdgeS004G028082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH4 = N3.frac (1208905197163608453291157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97a4acfcbef1cf04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-25205217914215062801 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-2291383446746823891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH5) = N3.frac (-2291383446746823891) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-2291383446746823891 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208905197163608453291157 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH5)) = N3.frac (1208905197163608453291157) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208905197163608453291157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208905197163608453291157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH5)) = q11EdgeS004G028082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P08AtanDown ^ 2) 4 1 q11EdgeS004G028082P08AtanH5 q11EdgeS004G028082P08AtanH4 q11EdgeS004G028082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ce0fac935eade1dc : q11EdgeS004G028082P08AtanH3 = N3.frac (1461477937882844590299885349276400360766682470165) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanH3_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 3 3 = q11EdgeS004G028082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH3 = N3.frac (1461477937882844590299885349276400360766682470165) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce0fac935eade1dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P08AtanH4 = N3.frac (1208905197163608453291157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97a4acfcbef1cf04
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-25205217914215062801 : Int) * (1208905197163608453291157 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-3385635436903986257069062840379841321438973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH4) = N3.frac (-3385635436903986257069062840379841321438973) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-3385635436903986257069062840379841321438973 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1461477937882844590299885349276400360766682470165 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH4)) = N3.frac (1461477937882844590299885349276400360766682470165) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1461477937882844590299885349276400360766682470165 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1461477937882844590299885349276400360766682470165 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH4)) = q11EdgeS004G028082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P08AtanDown ^ 2) 3 2 q11EdgeS004G028082P08AtanH4 q11EdgeS004G028082P08AtanH3 q11EdgeS004G028082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2731711a3d86724 : q11EdgeS004G028082P08AtanH2 = N3.frac (1766820752728454933323840625421914826353138306380078860606052400375596801) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanH2_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 2 4 = q11EdgeS004G028082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH2 = N3.frac (1766820752728454933323840625421914826353138306380078860606052400375596801) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2731711a3d86724
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P08AtanH3 = N3.frac (1461477937882844590299885349276400360766682470165) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce0fac935eade1dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-25205217914215062801 : Int) * (1461477937882844590299885349276400360766682470165 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-5262409985879251891375064200737894869118099108019503110760183404595 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH3) = N3.frac (-5262409985879251891375064200737894869118099108019503110760183404595) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-5262409985879251891375064200737894869118099108019503110760183404595 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1766820752728454933323840625421914826353138306380078860606052400375596801 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH3)) = N3.frac (1766820752728454933323840625421914826353138306380078860606052400375596801) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1766820752728454933323840625421914826353138306380078860606052400375596801 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1766820752728454933323840625421914826353138306380078860606052400375596801 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH3)) = q11EdgeS004G028082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P08AtanDown ^ 2) 2 3 q11EdgeS004G028082P08AtanH3 q11EdgeS004G028082P08AtanH2 q11EdgeS004G028082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a422fb83deccee23 : q11EdgeS004G028082P08AtanH1 = N3.frac (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanH1_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 1 5 = q11EdgeS004G028082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH1 = N3.frac (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a422fb83deccee23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P08AtanH2 = N3.frac (1766820752728454933323840625421914826353138306380078860606052400375596801) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2731711a3d86724
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-25205217914215062801 : Int) * (1766820752728454933323840625421914826353138306380078860606052400375596801 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-44533102087878194082902453205528304794359149739429718729390876789132519003783842414069699601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH2) = N3.frac (-44533102087878194082902453205528304794359149739429718729390876789132519003783842414069699601) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-44533102087878194082902453205528304794359149739429718729390876789132519003783842414069699601 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH2)) = N3.frac (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH2)) = q11EdgeS004G028082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P08AtanDown ^ 2) 1 4 q11EdgeS004G028082P08AtanH2 q11EdgeS004G028082P08AtanH1 q11EdgeS004G028082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9662e4f13c9e7e8a : q11EdgeS004G028082P08AtanH0 = N3.frac (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanH0_exact : hsum (-q11EdgeS004G028082P08AtanDown ^ 2) 0 6 = q11EdgeS004G028082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge8 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (-25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P08AtanH0 = N3.frac (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9662e4f13c9e7e8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P08AtanH1 = N3.frac (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a422fb83deccee23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-25205217914215062801 : Int) * (10679801580298286777392859823488143988099139534334045560579019866480731231346191398587568225584077 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-89728908703998905129011672202840538908829186811718004945847399753033918054155431282164526620017106859976029820206559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH1) = N3.frac (-89728908703998905129011672202840538908829186811718004945847399753033918054155431282164526620017106859976029820206559) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-89728908703998905129011672202840538908829186811718004945847399753033918054155431282164526620017106859976029820206559 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH1)) = N3.frac (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P08AtanDown ^ 2)) * q11EdgeS004G028082P08AtanH1)) = q11EdgeS004G028082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P08AtanDown ^ 2) 0 5 q11EdgeS004G028082P08AtanH1 q11EdgeS004G028082P08AtanH0 q11EdgeS004G028082P08AtanH1_exact hBridge33
theorem q11EdgeS004G028082P08AtanP0_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aea200441df387f7 : q11EdgeS004G028082P08AtanP1 = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanP1_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP1 = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aea200441df387f7
  have hBridge2 : q11EdgeS004G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge10 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25205217914215062801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08AtanP0 * (q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25205217914215062801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (25205217914215062801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P08AtanP0 * (q11EdgeS004G028082P08AtanDown ^ 2)) = q11EdgeS004G028082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08AtanDown ^ 2) 0 q11EdgeS004G028082P08AtanP0 q11EdgeS004G028082P08AtanP1 q11EdgeS004G028082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b0a71066998aa3d7 : q11EdgeS004G028082P08AtanP2 = N3.frac (635303010103067920924846686236373965601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanP2_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP2 = N3.frac (635303010103067920924846686236373965601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0a71066998aa3d7
  have hBridge2 : q11EdgeS004G028082P08AtanP1 = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aea200441df387f7
  have hBridge3 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge10 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25205217914215062801 : Int) * (25205217914215062801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (635303010103067920924846686236373965601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08AtanP1 * (q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (635303010103067920924846686236373965601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (635303010103067920924846686236373965601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (635303010103067920924846686236373965601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P08AtanP1 * (q11EdgeS004G028082P08AtanDown ^ 2)) = q11EdgeS004G028082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08AtanDown ^ 2) 1 q11EdgeS004G028082P08AtanP1 q11EdgeS004G028082P08AtanP2 q11EdgeS004G028082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f7f9dcba35e870b : q11EdgeS004G028082P08AtanP3 = N3.frac (16012950811204600591690178229395934355007107709439628708401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanP3_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP3 = N3.frac (16012950811204600591690178229395934355007107709439628708401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f7f9dcba35e870b
  have hBridge2 : q11EdgeS004G028082P08AtanP2 = N3.frac (635303010103067920924846686236373965601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0a71066998aa3d7
  have hBridge3 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge10 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (635303010103067920924846686236373965601 : Int) * (25205217914215062801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16012950811204600591690178229395934355007107709439628708401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08AtanP2 * (q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (16012950811204600591690178229395934355007107709439628708401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16012950811204600591690178229395934355007107709439628708401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16012950811204600591690178229395934355007107709439628708401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P08AtanP2 * (q11EdgeS004G028082P08AtanDown ^ 2)) = q11EdgeS004G028082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08AtanDown ^ 2) 2 q11EdgeS004G028082P08AtanP2 q11EdgeS004G028082P08AtanP3 q11EdgeS004G028082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_14d77b093ddd0e47 : q11EdgeS004G028082P08AtanP4 = N3.frac (403609914646018820806617163432758353057796297015695193381398348185942731291201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanP4_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP4 = N3.frac (403609914646018820806617163432758353057796297015695193381398348185942731291201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d77b093ddd0e47
  have hBridge2 : q11EdgeS004G028082P08AtanP3 = N3.frac (16012950811204600591690178229395934355007107709439628708401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f7f9dcba35e870b
  have hBridge3 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge10 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16012950811204600591690178229395934355007107709439628708401 : Int) * (25205217914215062801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (403609914646018820806617163432758353057796297015695193381398348185942731291201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08AtanP3 * (q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (403609914646018820806617163432758353057796297015695193381398348185942731291201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403609914646018820806617163432758353057796297015695193381398348185942731291201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (403609914646018820806617163432758353057796297015695193381398348185942731291201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P08AtanP3 * (q11EdgeS004G028082P08AtanDown ^ 2)) = q11EdgeS004G028082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08AtanDown ^ 2) 3 q11EdgeS004G028082P08AtanP3 q11EdgeS004G028082P08AtanP4 q11EdgeS004G028082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_209de59396dc17f5 : q11EdgeS004G028082P08AtanP5 = N3.frac (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanP5_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP5 = N3.frac (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_209de59396dc17f5
  have hBridge2 : q11EdgeS004G028082P08AtanP4 = N3.frac (403609914646018820806617163432758353057796297015695193381398348185942731291201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d77b093ddd0e47
  have hBridge3 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge10 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403609914646018820806617163432758353057796297015695193381398348185942731291201 : Int) * (25205217914215062801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08AtanP4 * (q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P08AtanP4 * (q11EdgeS004G028082P08AtanDown ^ 2)) = q11EdgeS004G028082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08AtanDown ^ 2) 4 q11EdgeS004G028082P08AtanP4 q11EdgeS004G028082P08AtanP5 q11EdgeS004G028082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9d3024a9ca9f275 : q11EdgeS004G028082P08AtanP6 = N3.frac (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanP6_exact : (q11EdgeS004G028082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P08AtanP6 = N3.frac (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9d3024a9ca9f275
  have hBridge2 : q11EdgeS004G028082P08AtanP5 = N3.frac (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_209de59396dc17f5
  have hBridge3 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5020479849 : Int) * (5020479849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (25205217914215062801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P08AtanDown ^ 2) = (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanDown) := pow_two q11EdgeS004G028082P08AtanDown
  have hBridge10 : (q11EdgeS004G028082P08AtanDown ^ 2) = N3.frac (25205217914215062801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10173075850990646029731246588596614741428027689467621813904139229317173323776709908391790033714001 : Int) * (25205217914215062801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P08AtanP5 * (q11EdgeS004G028082P08AtanDown ^ 2)) = N3.frac (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P08AtanP5 * (q11EdgeS004G028082P08AtanDown ^ 2)) = q11EdgeS004G028082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P08AtanDown ^ 2) 5 q11EdgeS004G028082P08AtanP5 q11EdgeS004G028082P08AtanP6 q11EdgeS004G028082P08AtanP5_exact hBridge19
def q11EdgeS004G028082P08AtanSeries : QI := ⟨((1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107 : Rat) / (65 * 2 ^ 520)), ((1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS004G028082P08AtanShifted : QI := ⟨((13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Rat) / (6198883056640625 * 2 ^ 520)), ((13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Rat) / (6198883056640625 * 2 ^ 520))⟩
def q11EdgeS004G028082P08AtanPositive : QI := ⟨((13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Rat) / (6198883056640625 * 2 ^ 520)), ((13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Rat) / (6198883056640625 * 2 ^ 520))⟩
def q11EdgeS004G028082P08AtanValue : QI := ⟨((712557396563 : Rat) / 1099511627776), ((712557396565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9e395335acbd9093 : q11EdgeS004G028082P08AtanSeries.lo = N3.frac (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7c38dc4bdbe3708 : q11EdgeS004G028082P08AtanSeries.hi = N3.frac (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanSeries_exact : atser q11EdgeS004G028082P08AtanRatio = q11EdgeS004G028082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P08AtanRatio q11EdgeS004G028082P08AtanDown q11EdgeS004G028082P08AtanUp q11EdgeS004G028082P08AtanH0 q11EdgeS004G028082P08AtanP6 q11EdgeS004G028082P08AtanSeries
    q11EdgeS004G028082P08AtanDown_exact q11EdgeS004G028082P08AtanUp_exact q11EdgeS004G028082P08AtanH0_exact q11EdgeS004G028082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P08AtanDown = N3.frac (5020479849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P08AtanUp = N3.frac (2510239925) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082P08AtanH0 = N3.frac (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9662e4f13c9e7e8a
  have hBridge7 : q11EdgeS004G028082P08AtanP6 = N3.frac (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9d3024a9ca9f275
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5020479849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5020479849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (5020479849 : Int) * (12911159661525838949374466848342856531109620134959305846148350935303485076166151817716944601874069140072655883833917260321 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (64820216907912135038153841967223850257533889497607855435615690135271449524364395376722641559558091753367527260699466468174867771529 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanH0) = N3.frac (64820216907912135038153841967223850257533889497607855435615690135271449524364395376722641559558091753367527260699466468174867771529) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5020479849 : Int) * (256414593682058076142314500080400313168963484085666732841596249327642295976450583331391944219757993727868331487976801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) = N3.frac (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) / (13 : Rat)) = N3.frac (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((64820216907912135038153841967223850257533889497607855435615690135271449524364395376722641559558091753367527260699466468174867771529 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanH0) - ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) / (13 : Rat))) = N3.frac (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((64820216907912135038153841967223850257533889497607855435615690135271449524364395376722641559558091753367527260699466468174867771529 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1287324300570295284120197603874158652118070504068922021960900478743407945629863932159548545076227035167431347960639715199983049 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (1018716840088944384094513049970434542976124763680707114231750853277188592748598046358786551657121777910592858631757689902097962792245767515917488912152335597 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanH0) + ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) / (13 : Rat))) = N3.frac (1018716840088944384094513049970434542976124763680707114231750853277188592748598046358786551657121777910592858631757689902097962792245767515917488912152335597) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2510239925 : Int) * 1099511627776 - (5020479849 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082P08AtanUp - q11EdgeS004G028082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((1018716840088944384094513049970434542976124763680707114231750853277188592748598046358786551657121777910592858631757689902097962792245767515917488912152335597 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 520 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037 : Int) * ((65 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanH0) + ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P08AtanUp - q11EdgeS004G028082P08AtanDown)) = N3.frac (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P08AtanSeries.lo = N3.frac (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e395335acbd9093
  have hBridge52 : q11EdgeS004G028082P08AtanSeries.hi = N3.frac (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7c38dc4bdbe3708
  have hInt53 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanH0) - ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) / (13 : Rat))) = q11EdgeS004G028082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanH0) + ((q11EdgeS004G028082P08AtanDown * q11EdgeS004G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P08AtanUp - q11EdgeS004G028082P08AtanDown)) = q11EdgeS004G028082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23187a59bb152447 : q11EdgeS004G028082P08AtanShifted.lo = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f08a599d260ea20 : q11EdgeS004G028082P08AtanShifted.hi = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanShifted_exact : atanS q11EdgeS004G028082P08AtanReduced = q11EdgeS004G028082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P08AtanReduced q11EdgeS004G028082P08AtanRatio q11EdgeS004G028082P08AtanIndex q11EdgeS004G028082P08AtanSeries q11EdgeS004G028082P08AtanShifted
    q11EdgeS004G028082P08AtanIndex_exact q11EdgeS004G028082P08AtanRatio_exact q11EdgeS004G028082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P08AtanSeries.lo = N3.frac (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e395335acbd9093
  have hBridge9 : q11EdgeS004G028082P08AtanSeries.hi = N3.frac (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7c38dc4bdbe3708
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt12 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((643501108793284386802 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (1018716840088944384094513049957561299970421810839505138193009266756007887707908826139177546869687698454294219310162204451335692440571454036311091760152505107 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * 1000000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P08AtanSeries.lo) = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt17 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt18 : ((643501108793284386803 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (1018716840291858039865052545010238362912680573554365993504973978083033795124247209382071316964941674609719836757146440424989393280449885935071227457061197037 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * 1000000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P08AtanSeries.hi) = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P08AtanShifted.lo = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23187a59bb152447
  have hBridge21 : q11EdgeS004G028082P08AtanShifted.hi = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f08a599d260ea20
  have hInt22 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P08AtanSeries.lo) = q11EdgeS004G028082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt27 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt28 : (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P08AtanSeries.hi) = q11EdgeS004G028082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9da5a61a85d999bc : q11EdgeS004G028082P08AtanPositive.lo = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebd84b712f058d17 : q11EdgeS004G028082P08AtanPositive.hi = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P08AtanPositive_exact : atanP q11EdgeS004G028082P08AtanMagnitude = q11EdgeS004G028082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P08AtanMagnitude q11EdgeS004G028082P08AtanReduced q11EdgeS004G028082P08AtanShifted q11EdgeS004G028082P08AtanPositive
    q11EdgeS004G028082P08AtanReduced_exact q11EdgeS004G028082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P08AtanMagnitude = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hInt5 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (4165639482148359515471 : Int) * 1 ≤ (1 : Int) * 5501670349150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1336030867001640484529 rfl
  have hBridge8 : q11EdgeS004G028082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P08AtanShifted.lo = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23187a59bb152447
  have hBridge10 : q11EdgeS004G028082P08AtanShifted.hi = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f08a599d260ea20
  have hBridge11 : q11EdgeS004G028082P08AtanPositive.lo = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9da5a61a85d999bc
  have hBridge12 : q11EdgeS004G028082P08AtanPositive.hi = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebd84b712f058d17
  have hInt13 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt14 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt15 : (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G028082P08AtanShifted.lo = q11EdgeS004G028082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt18 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt19 : (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G028082P08AtanShifted.hi = q11EdgeS004G028082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G028082P08AtanValue_exact : atanI q11EdgeS004G028082P08AtanArgument = q11EdgeS004G028082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P08AtanArgument q11EdgeS004G028082P08AtanMagnitude q11EdgeS004G028082P08AtanPositive q11EdgeS004G028082P08AtanValue
    q11EdgeS004G028082P08AtanMagnitude_exact q11EdgeS004G028082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P08AtanArgument = N3.frac (4165639482148359515471) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (4165639482148359515471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4165639482148359515471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P08AtanPositive.lo = N3.frac (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9da5a61a85d999bc
  have hBridge10 : q11EdgeS004G028082P08AtanPositive.hi = N3.frac (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebd84b712f058d17
  have hInt11 : 0 < ((6198883056640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt12 : (712557396563 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) ≤ (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6216628616147202168084796248628289193311569061180840335065303897330787129801733355514333403088768437364757221062363397322111898258386386334223285109633098054515714359820288 rfl
  have hInt13 : (13788950565623824185370428003486381681085426802366548520879897546718212476720729068739039033190792232237348705253308582535498822246566295192025521055611033134714584864972963 : Int) * 1099511627776 < ((712557396563 : Int)+1) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15060410335177719987000936780751105296096604238099080796576089995294082546828651251226922197029608584116006225766777064237800269289868668512412144221310901945484285640179711 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P08AtanPositive.lo) = N3.frac (712557396563) 1099511627776 := root129_rdn_cert (712557396563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6198883056640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt16 : ((712557396565 : Int)-1) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) < (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6216628639541553901059274805037887381120295049983215133038628286329290085482961955404918058744560207633120453443801972244145046018245119828331069080701376995014566406520831 rfl
  have hInt17 : (13788950565643175539587351280292919488424062298380667300527078233533634852706986473606823907492290435309840237175504161016258998996759086156625759884928076711327882891960157 : Int) * 1099511627776 ≤ (712557396565 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15060410311783368254026458224341507108287878249296705998602765606295579591147422651336337541373816813847642993385338489315767121530009935018304360250242623004985433593479168 rfl
  have hBridge18 : (rup q11EdgeS004G028082P08AtanPositive.hi) = N3.frac (712557396565) 1099511627776 := root129_rup_cert (712557396565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P08AtanValue.lo = N3.frac (712557396563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G028082P08AtanValue.hi = N3.frac (712557396565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (712557396563 : Int) * 1099511627776 = (712557396563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P08AtanPositive.lo) = q11EdgeS004G028082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (712557396565 : Int) * 1099511627776 = (712557396565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P08AtanPositive.hi) = q11EdgeS004G028082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P08 : EV := ⟨⟨((-22034734637 : Rat) / 1099511627776), ((-22034734633 : Rat) / 1099511627776)⟩, ⟨((251727522851 : Rat) / 2199023255552), ((251727522855 : Rat) / 2199023255552)⟩, ⟨((712557396563 : Rat) / 1099511627776), ((712557396565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082P08AtU_exact : edge q11EdgeS004G028082P08U q11EdgeS004G028082Y = q11EdgeS004G028082P08 := by
  refine q11Edge082_exact q11EdgeS004G028082P08U q11EdgeS004G028082Y q11EdgeS004G028082P08LogArgument q11EdgeS004G028082P08AtanArgument q11EdgeS004G028082P08LogValue q11EdgeS004G028082P08AtanValue q11EdgeS004G028082P08
    q11EdgeS004G028082P08LogArgument_exact q11EdgeS004G028082P08AtanArgument_exact q11EdgeS004G028082P08LogValue_exact q11EdgeS004G028082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P08U = N3.frac (4165639482148359515471) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (4165639482148359515471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4165639482148359515471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P08LogValue.lo = N3.frac (251727522851) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P08LogValue.hi = N3.frac (251727522855) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (251727522851 : Int) * (2199023255552 : Int) = (251727522851 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) = N3.frac (251727522851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (251727522855 : Int) * (2199023255552 : Int) = (251727522855 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) = N3.frac (251727522855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P08AtanValue.lo = N3.frac (712557396563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082P08AtanValue.hi = N3.frac (712557396565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((251727522851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1947295732701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1947295732701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4165639482148359515471 : Int) * (-1947295732701 : Int) * (13533621040016699808050881495040000 : Int) = (-8111731987558303952264266290117171 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) - (1 : Rat))) = N3.frac (-8111731987558303952264266290117171) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (712557396563 : Int) * (10573141437513046725039751168 : Int) = (6125399844903398781205390625 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.lo) = N3.frac (6125399844903398781205390625) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8111731987558303952264266290117171 : Int) * 10573141437513046725039751168 + (6125399844903398781205390625 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (-271220186081953512321366290117171 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.lo)) = N3.frac (-271220186081953512321366290117171) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((251727522855 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1947295732697 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1947295732697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4165639482148359515471 : Int) * (-1947295732697 : Int) * (13533621040016699808050881495040000 : Int) = (-8111731987541641394335672852055287 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) - (1 : Rat))) = N3.frac (-8111731987541641394335672852055287) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (712557396565 : Int) * (10573141437513046725039751168 : Int) = (6125399844920591501046484375 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.hi) = N3.frac (6125399844920591501046484375) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8111731987541641394335672852055287 : Int) * 10573141437513046725039751168 + (6125399844920591501046484375 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (-271220186043284272996172852055287 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.hi)) = N3.frac (-271220186043284272996172852055287) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-22034734637 : Int) * 13533621040016699808050881495040000 ≤ (-271220186081953512321366290117171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9809612248464087866075283722338304 rfl
  have hInt80 : (-271220186081953512321366290117171 : Int) * 1099511627776 < ((-22034734637 : Int)+1) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3724008791552611941975597772701695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.lo))) = N3.frac (-22034734637) 1099511627776 := root129_rdn_cert (-22034734637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-22034734633 : Int)-1) * 13533621040016699808050881495040000 < (-271220186043284272996172852055287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11726027403717137331418550698508287 rfl
  have hInt84 : (-271220186043284272996172852055287 : Int) * 1099511627776 ≤ (-22034734633 : Int) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1807593636299562476632330796531712 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.hi))) = N3.frac (-22034734633) 1099511627776 := root129_rup_cert (-22034734633 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P08.g.lo = N3.frac (-22034734637) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-22034734637 : Int) * 1099511627776 = (-22034734637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.lo))) = q11EdgeS004G028082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P08.g.hi = N3.frac (-22034734633) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-22034734633 : Int) * 1099511627776 = (-22034734633 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P08AtanValue.hi))) = q11EdgeS004G028082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P08.l.lo = N3.frac (251727522851) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (251727522851 : Int) * 2199023255552 = (251727522851 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.lo) = q11EdgeS004G028082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P08.l.hi = N3.frac (251727522855) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (251727522855 : Int) * 2199023255552 = (251727522855 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P08LogValue.hi) = q11EdgeS004G028082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P08.a.lo = N3.frac (712557396563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (712557396563 : Int) * 1099511627776 = (712557396563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082P08AtanValue.lo = q11EdgeS004G028082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P08.a.hi = N3.frac (712557396565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (712557396565 : Int) * 1099511627776 = (712557396565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082P08AtanValue.hi = q11EdgeS004G028082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P08_exact : edge (q11EdgeS004G028082X - pinnedEdge 8) q11EdgeS004G028082Y = q11EdgeS004G028082P08 := by
  rw [q11EdgeS004G028082P08U_exact]
  exact q11EdgeS004G028082P08AtU_exact

end Li2Lean.P0.Q11Data
end
