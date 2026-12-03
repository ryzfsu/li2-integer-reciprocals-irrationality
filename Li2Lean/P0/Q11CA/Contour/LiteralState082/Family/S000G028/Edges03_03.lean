/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082P03U : Rat := ((2226286839274570698111 : Rat) / 1250597472556023351250)
def q11EdgeS000G028082P03LogArgument : Rat := ((4960269598015960754597168240519161898968321 : Rat) / 1563994038363513579201598047135280876562500)
def q11EdgeS000G028082P03AtanArgument : Rat := ((2226286839274570698111 : Rat) / 62582004512500000000)
theorem q11EdgeS000G028082P03U_exact : q11EdgeS000G028082X - pinnedEdge 3 = q11EdgeS000G028082P03U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (20 : Int) * 5002389890224093405000) * (1250597472556023351250 : Int) = (2226286839274570698111 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 3) = N3.frac (2226286839274570698111) (1250597472556023351250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P03U = N3.frac (2226286839274570698111) (1250597472556023351250) := rfl
  have hInt9 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226286839274570698111 : Int) * 1250597472556023351250 = (2226286839274570698111 : Int) * 1250597472556023351250 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 3) = q11EdgeS000G028082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P03LogArgument_exact : q11EdgeS000G028082P03U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P03LogArgument := by
  have hBridge1 : q11EdgeS000G028082P03U = N3.frac (2226286839274570698111) (1250597472556023351250) := rfl
  have hInt2 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226286839274570698111 : Int) * (2226286839274570698111 : Int) * (1563994038363513579201598047135280876562500 : Int) = (4956353090727158184234511990519161898968321 : Int) * 1250597472556023351250 * 1250597472556023351250 := rfl
  have hBridge6 : (q11EdgeS000G028082P03U * q11EdgeS000G028082P03U) = N3.frac (4956353090727158184234511990519161898968321) (1563994038363513579201598047135280876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03U ^ 2) = (q11EdgeS000G028082P03U * q11EdgeS000G028082P03U) := pow_two q11EdgeS000G028082P03U
  have hBridge8 : (q11EdgeS000G028082P03U ^ 2) = N3.frac (4956353090727158184234511990519161898968321) (1563994038363513579201598047135280876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4956353090727158184234511990519161898968321 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 1563994038363513579201598047135280876562500) * (1563994038363513579201598047135280876562500 : Int) = (4960269598015960754597168240519161898968321 : Int) * 1563994038363513579201598047135280876562500 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P03U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (4960269598015960754597168240519161898968321) (1563994038363513579201598047135280876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P03LogArgument = N3.frac (4960269598015960754597168240519161898968321) (1563994038363513579201598047135280876562500) := rfl
  have hInt23 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4960269598015960754597168240519161898968321 : Int) * 1563994038363513579201598047135280876562500 = (4960269598015960754597168240519161898968321 : Int) * 1563994038363513579201598047135280876562500 := rfl
  have hBridge26 : ((q11EdgeS000G028082P03U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P03AtanArgument_exact : q11EdgeS000G028082P03U / q11EdgeS000G028082Y = q11EdgeS000G028082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P03U = N3.frac (2226286839274570698111) (1250597472556023351250) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (62582004512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226286839274570698111 : Int) * 1000477978044818681 * (62582004512500000000 : Int) = (2226286839274570698111 : Int) * 1250597472556023351250 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P03U / q11EdgeS000G028082Y) = N3.frac (2226286839274570698111) (62582004512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P03AtanArgument = N3.frac (2226286839274570698111) (62582004512500000000) := rfl
  have hInt10 : (62582004512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62582004512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226286839274570698111 : Int) * 62582004512500000000 = (2226286839274570698111 : Int) * 62582004512500000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P03U / q11EdgeS000G028082Y) = q11EdgeS000G028082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P03LogK : Int := 2
def q11EdgeS000G028082P03LogDown : Rat := ((871786267425 : Rat) / 1099511627776)
def q11EdgeS000G028082P03LogUp : Rat := ((435893133713 : Rat) / 549755813888)
def q11EdgeS000G028082P03LogY : Rat := ((-227725360351 : Rat) / 1971297895201)
theorem q11EdgeS000G028082P03LogK_exact : logRed q11EdgeS000G028082P03LogArgument = q11EdgeS000G028082P03LogK := by
  have hBridge1 : q11EdgeS000G028082P03LogArgument = N3.frac (4960269598015960754597168240519161898968321) (1563994038363513579201598047135280876562500) := rfl
  have hInt2 : (1563994038363513579201598047135280876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-651425264803418872382561084599362056091419 : Int) * 4960269598015960754597168240519161898968321 + (2066021261669840543466558390743763917615127 : Int) * 1563994038363513579201598047135280876562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P03LogArgument.num = (4960269598015960754597168240519161898968321 : Int) ∧ q11EdgeS000G028082P03LogArgument.den = (1563994038363513579201598047135280876562500 : Nat) := N3.canonical hInt2 (-651425264803418872382561084599362056091419) (2066021261669840543466558390743763917615127) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4960269598015960754597168240519161898968321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4960269598015960754597168240519161898968321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4960269598015960754597168240519161898968321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563994038363513579201598047135280876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563994038363513579201598047135280876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563994038363513579201598047135280876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127988076727027158403196094270561753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4960269598015960754597168240519161898968321 : Int) * 1 * (3127988076727027158403196094270561753125000 : Int) = (4960269598015960754597168240519161898968321 : Int) * 1563994038363513579201598047135280876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P03LogArgument / pow2z (1 : Int)) = N3.frac (4960269598015960754597168240519161898968321) (3127988076727027158403196094270561753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3127988076727027158403196094270561753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127988076727027158403196094270561753124999 rfl
  have hInt41 : (4 : Int) * 3127988076727027158403196094270561753125000 < (4960269598015960754597168240519161898968321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368856487139773630178720344475238684404962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4960269598015960754597168240519161898968321 : Int) - (Nat.log2 1563994038363513579201598047135280876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G028082P03LogDown_exact : rdn (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK) = q11EdgeS000G028082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogArgument = N3.frac (4960269598015960754597168240519161898968321) (1563994038363513579201598047135280876562500) := rfl
  have hInt10 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960269598015960754597168240519161898968321 : Int) * 1 * (6255976153454054316806392188541123506250000 : Int) = (4960269598015960754597168240519161898968321 : Int) * 1563994038363513579201598047135280876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK) = N3.frac (4960269598015960754597168240519161898968321) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6255976153454054316806392188541123506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871786267425 : Int) * 6255976153454054316806392188541123506250000 ≤ (4960269598015960754597168240519161898968321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2815155233812634864410661224321718861434096 rfl
  have hInt18 : (4960269598015960754597168240519161898968321 : Int) * 1099511627776 < ((871786267425 : Int)+1) * 6255976153454054316806392188541123506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3440820919641419452395730964219404644815903 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK)) = N3.frac (871786267425) 1099511627776 := root129_rdn_cert (871786267425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P03LogDown = N3.frac (871786267425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871786267425 : Int) * 1099511627776 = (871786267425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK)) = q11EdgeS000G028082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P03LogUp_exact : rup (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK) = q11EdgeS000G028082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogArgument = N3.frac (4960269598015960754597168240519161898968321) (1563994038363513579201598047135280876562500) := rfl
  have hInt10 : (1563994038363513579201598047135280876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255976153454054316806392188541123506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960269598015960754597168240519161898968321 : Int) * 1 * (6255976153454054316806392188541123506250000 : Int) = (4960269598015960754597168240519161898968321 : Int) * 1563994038363513579201598047135280876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK) = N3.frac (4960269598015960754597168240519161898968321) (6255976153454054316806392188541123506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6255976153454054316806392188541123506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871786267426 : Int)-1) * 6255976153454054316806392188541123506250000 < (4960269598015960754597168240519161898968321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2815155233812634864410661224321718861434095 rfl
  have hInt18 : (4960269598015960754597168240519161898968321 : Int) * 1099511627776 ≤ (871786267426 : Int) * 6255976153454054316806392188541123506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3440820919641419452395730964219404644815904 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK)) = N3.frac (871786267426) 1099511627776 := root129_rup_cert (871786267426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P03LogUp = N3.frac (435893133713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871786267426 : Int) * 549755813888 = (435893133713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P03LogArgument / pow2z q11EdgeS000G028082P03LogK)) = q11EdgeS000G028082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P03LogY_exact : logCoordinate q11EdgeS000G028082P03LogDown = q11EdgeS000G028082P03LogY := by
  have hBridge1 : q11EdgeS000G028082P03LogDown = N3.frac (871786267425) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871786267425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227725360351 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P03LogDown - (1 : Rat)) = N3.frac (-227725360351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871786267425 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971297895201 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P03LogDown + (1 : Rat)) = N3.frac (1971297895201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227725360351 : Int) * 1099511627776 * (1971297895201 : Int) = (-227725360351 : Int) * 1099511627776 * (1971297895201 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P03LogDown - (1 : Rat)) / (q11EdgeS000G028082P03LogDown + (1 : Rat))) = N3.frac (-227725360351) (1971297895201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P03LogDown = ((q11EdgeS000G028082P03LogDown - (1 : Rat)) / (q11EdgeS000G028082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P03LogDown = N3.frac (-227725360351) (1971297895201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt23 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227725360351 : Int) * 1971297895201 = (-227725360351 : Int) * 1971297895201 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P03LogDown = q11EdgeS000G028082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P03LogH0 : Rat := ((3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308 : Rat) / 3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465)
def q11EdgeS000G028082P03LogH1 : Rat := ((265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243 : Rat) / 790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465)
def q11EdgeS000G028082P03LogH2 : Rat := ((41059150278489284976307285084274708827914268460287141670551639376907855515488 : Rat) / 203337176237514130020355475570500189501294499055478304445726247381381145211465)
def q11EdgeS000G028082P03LogH3 : Rat := ((1510697242350755811100059884412724693478671823049839 : Rat) / 10465073127388893156846759253114049049117022621815093)
def q11EdgeS000G028082P03LogH4 : Rat := ((43212898865585755792723220 : Rat) / 384715523770765385104209699)
def q11EdgeS000G028082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P03LogP1 : Rat := ((51858839746992802843201 : Rat) / 3886015391623892778830401)
def q11EdgeS000G028082P03LogP2 : Rat := ((2689339259904280551606853306819359989391926401 : Rat) / 15101115623937796763126636728880301658177521820801)
def q11EdgeS000G028082P03LogP3 : Rat := ((139466013704672312088769331264421011232327360615264979876027335249601 : Rat) / 58683167745314323238197828447474802164875757303168341831378426372692971201)
def q11EdgeS000G028082P03LogP4 : Rat := ((7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801 : Rat) / 228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601)
def q11EdgeS000G028082P03LogP5 : Rat := ((375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001 : Rat) / 886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001)
def q11EdgeS000G028082P03LogP6 : Rat := ((19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201 : Rat) / 3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401)
theorem q11EdgeS000G028082P03LogH6_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 6 0 = q11EdgeS000G028082P03LogH6 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P03LogH5_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 5 1 = q11EdgeS000G028082P03LogH5 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51858839746992802843201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3886015391623892778830401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH6)) = q11EdgeS000G028082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 5 0 q11EdgeS000G028082P03LogH6 q11EdgeS000G028082P03LogH5 q11EdgeS000G028082P03LogH6_exact hBridge32
theorem q11EdgeS000G028082P03LogH4_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 4 2 = q11EdgeS000G028082P03LogH4 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH4 = N3.frac (43212898865585755792723220) (384715523770765385104209699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42746169307862820567134411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51858839746992802843201 : Int) * (1 : Int) * (42746169307862820567134411 : Int) = (51858839746992802843201 : Int) * 3886015391623892778830401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH5) = N3.frac (51858839746992802843201) (42746169307862820567134411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42746169307862820567134411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384715523770765385104209699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42746169307862820567134411 + (51858839746992802843201 : Int) * 9) * (384715523770765385104209699 : Int) = (43212898865585755792723220 : Int) * 9 * 42746169307862820567134411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH5)) = N3.frac (43212898865585755792723220) (384715523770765385104209699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384715523770765385104209699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384715523770765385104209699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43212898865585755792723220 : Int) * 384715523770765385104209699 = (43212898865585755792723220 : Int) * 384715523770765385104209699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH5)) = q11EdgeS000G028082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 4 1 q11EdgeS000G028082P03LogH5 q11EdgeS000G028082P03LogH4 q11EdgeS000G028082P03LogH5_exact hBridge32
theorem q11EdgeS000G028082P03LogH3_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 3 3 = q11EdgeS000G028082P03LogH3 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH3 = N3.frac (1510697242350755811100059884412724693478671823049839) (10465073127388893156846759253114049049117022621815093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P03LogH4 = N3.frac (43212898865585755792723220) (384715523770765385104209699) := rfl
  have hInt19 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384715523770765385104209699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495010446769841879549537036159149864159574660259299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51858839746992802843201 : Int) * (43212898865585755792723220 : Int) * (1495010446769841879549537036159149864159574660259299 : Int) = (2240970797273418792931835464796404188442451827220 : Int) * 3886015391623892778830401 * 384715523770765385104209699 := rfl
  have hBridge23 : ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH4) = N3.frac (2240970797273418792931835464796404188442451827220) (1495010446769841879549537036159149864159574660259299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495010446769841879549537036159149864159574660259299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10465073127388893156846759253114049049117022621815093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495010446769841879549537036159149864159574660259299 + (2240970797273418792931835464796404188442451827220 : Int) * 7) * (10465073127388893156846759253114049049117022621815093 : Int) = (1510697242350755811100059884412724693478671823049839 : Int) * 7 * 1495010446769841879549537036159149864159574660259299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH4)) = N3.frac (1510697242350755811100059884412724693478671823049839) (10465073127388893156846759253114049049117022621815093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10465073127388893156846759253114049049117022621815093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10465073127388893156846759253114049049117022621815093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1510697242350755811100059884412724693478671823049839 : Int) * 10465073127388893156846759253114049049117022621815093 = (1510697242350755811100059884412724693478671823049839 : Int) * 10465073127388893156846759253114049049117022621815093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH4)) = q11EdgeS000G028082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 3 2 q11EdgeS000G028082P03LogH4 q11EdgeS000G028082P03LogH3 q11EdgeS000G028082P03LogH4_exact hBridge32
theorem q11EdgeS000G028082P03LogH2_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 2 4 = q11EdgeS000G028082P03LogH2 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH2 = N3.frac (41059150278489284976307285084274708827914268460287141670551639376907855515488) (203337176237514130020355475570500189501294499055478304445726247381381145211465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P03LogH3 = N3.frac (1510697242350755811100059884412724693478671823049839) (10465073127388893156846759253114049049117022621815093) := rfl
  have hInt19 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10465073127388893156846759253114049049117022621815093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40667435247502826004071095114100037900258899811095660889145249476276229042293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51858839746992802843201 : Int) * (1510697242350755811100059884412724693478671823049839 : Int) * (40667435247502826004071095114100037900258899811095660889145249476276229042293 : Int) = (78343006197291794447237994034934185531073729838296156281277980126325294639 : Int) * 3886015391623892778830401 * 10465073127388893156846759253114049049117022621815093 := rfl
  have hBridge23 : ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH3) = N3.frac (78343006197291794447237994034934185531073729838296156281277980126325294639) (40667435247502826004071095114100037900258899811095660889145249476276229042293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40667435247502826004071095114100037900258899811095660889145249476276229042293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203337176237514130020355475570500189501294499055478304445726247381381145211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40667435247502826004071095114100037900258899811095660889145249476276229042293 + (78343006197291794447237994034934185531073729838296156281277980126325294639 : Int) * 5) * (203337176237514130020355475570500189501294499055478304445726247381381145211465 : Int) = (41059150278489284976307285084274708827914268460287141670551639376907855515488 : Int) * 5 * 40667435247502826004071095114100037900258899811095660889145249476276229042293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH3)) = N3.frac (41059150278489284976307285084274708827914268460287141670551639376907855515488) (203337176237514130020355475570500189501294499055478304445726247381381145211465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203337176237514130020355475570500189501294499055478304445726247381381145211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203337176237514130020355475570500189501294499055478304445726247381381145211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41059150278489284976307285084274708827914268460287141670551639376907855515488 : Int) * 203337176237514130020355475570500189501294499055478304445726247381381145211465 = (41059150278489284976307285084274708827914268460287141670551639376907855515488 : Int) * 203337176237514130020355475570500189501294499055478304445726247381381145211465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH3)) = q11EdgeS000G028082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 2 3 q11EdgeS000G028082P03LogH3 q11EdgeS000G028082P03LogH2 q11EdgeS000G028082P03LogH3_exact hBridge32
theorem q11EdgeS000G028082P03LogH1_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 1 5 = q11EdgeS000G028082P03LogH1 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH1 = N3.frac (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243) (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P03LogH2 = N3.frac (41059150278489284976307285084274708827914268460287141670551639376907855515488) (203337176237514130020355475570500189501294499055478304445726247381381145211465) := rfl
  have hInt19 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203337176237514130020355475570500189501294499055478304445726247381381145211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51858839746992802843201 : Int) * (41059150278489284976307285084274708827914268460287141670551639376907855515488 : Int) * (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) = (2129279894439870741700346197113229636301134729328142744999585268672032924613700160005616195890997088 : Int) * 3886015391623892778830401 * 203337176237514130020355475570500189501294499055478304445726247381381145211465 := rfl
  have hBridge23 : ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH2) = N3.frac (2129279894439870741700346197113229636301134729328142744999585268672032924613700160005616195890997088) (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 + (2129279894439870741700346197113229636301134729328142744999585268672032924613700160005616195890997088 : Int) * 3) * (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) = (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243 : Int) * 3 * 790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH2)) = N3.frac (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243) (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243 : Int) * 790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 = (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243 : Int) * 790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH2)) = q11EdgeS000G028082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 1 4 q11EdgeS000G028082P03LogH2 q11EdgeS000G028082P03LogH1 q11EdgeS000G028082P03LogH2_exact hBridge32
theorem q11EdgeS000G028082P03LogH0_exact : hsum (q11EdgeS000G028082P03LogY ^ 2) 0 6 = q11EdgeS000G028082P03LogH0 := by
  have hBridge1 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt2 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge6 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge8 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P03LogH0 = N3.frac (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308) (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P03LogH1 = N3.frac (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243) (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465) := rfl
  have hInt19 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51858839746992802843201 : Int) * (265519745410546529662175744275629558721191382429305356550526622030759604699706889950793476417396246243 : Int) * (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) = (13769545926907860218196803705738061899927543921710182449579025516166657302938388479153864561226459118870845510965475114343843 : Int) * 3886015391623892778830401 * 790171396548319976761426194235548987254670743099931641416581110286262715325279569372363580664515747465 := rfl
  have hBridge23 : ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH1) = N3.frac (13769545926907860218196803705738061899927543921710182449579025516166657302938388479153864561226459118870845510965475114343843) (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 + (13769545926907860218196803705738061899927543921710182449579025516166657302938388479153864561226459118870845510965475114343843 : Int) * 1) * (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) = (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308 : Int) * 1 * 3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH1)) = N3.frac (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308) (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308 : Int) * 3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 = (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308 : Int) * 3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P03LogY ^ 2) * q11EdgeS000G028082P03LogH1)) = q11EdgeS000G028082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 0 5 q11EdgeS000G028082P03LogH1 q11EdgeS000G028082P03LogH0 q11EdgeS000G028082P03LogH1_exact hBridge32
theorem q11EdgeS000G028082P03LogP0_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P03LogP0 := by
  have hBridge1 : q11EdgeS000G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P03LogP1_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P03LogP1 := by
  have hBridge1 : q11EdgeS000G028082P03LogP1 = N3.frac (51858839746992802843201) (3886015391623892778830401) := rfl
  have hBridge2 : q11EdgeS000G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt4 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge8 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge10 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51858839746992802843201 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1 * 3886015391623892778830401 := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogP0 * (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51858839746992802843201 : Int) * 3886015391623892778830401 = (51858839746992802843201 : Int) * 3886015391623892778830401 := rfl
  have hBridge19 : (q11EdgeS000G028082P03LogP0 * (q11EdgeS000G028082P03LogY ^ 2)) = q11EdgeS000G028082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 0 q11EdgeS000G028082P03LogP0 q11EdgeS000G028082P03LogP1 q11EdgeS000G028082P03LogP0_exact hBridge19
theorem q11EdgeS000G028082P03LogP2_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P03LogP2 := by
  have hBridge1 : q11EdgeS000G028082P03LogP2 = N3.frac (2689339259904280551606853306819359989391926401) (15101115623937796763126636728880301658177521820801) := rfl
  have hBridge2 : q11EdgeS000G028082P03LogP1 = N3.frac (51858839746992802843201) (3886015391623892778830401) := rfl
  have hBridge3 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt4 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge8 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge10 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge9.trans hBridge8
  have hInt11 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15101115623937796763126636728880301658177521820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51858839746992802843201 : Int) * (51858839746992802843201 : Int) * (15101115623937796763126636728880301658177521820801 : Int) = (2689339259904280551606853306819359989391926401 : Int) * 3886015391623892778830401 * 3886015391623892778830401 := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogP1 * (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (2689339259904280551606853306819359989391926401) (15101115623937796763126636728880301658177521820801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15101115623937796763126636728880301658177521820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15101115623937796763126636728880301658177521820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2689339259904280551606853306819359989391926401 : Int) * 15101115623937796763126636728880301658177521820801 = (2689339259904280551606853306819359989391926401 : Int) * 15101115623937796763126636728880301658177521820801 := rfl
  have hBridge19 : (q11EdgeS000G028082P03LogP1 * (q11EdgeS000G028082P03LogY ^ 2)) = q11EdgeS000G028082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 1 q11EdgeS000G028082P03LogP1 q11EdgeS000G028082P03LogP2 q11EdgeS000G028082P03LogP1_exact hBridge19
theorem q11EdgeS000G028082P03LogP3_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P03LogP3 := by
  have hBridge1 : q11EdgeS000G028082P03LogP3 = N3.frac (139466013704672312088769331264421011232327360615264979876027335249601) (58683167745314323238197828447474802164875757303168341831378426372692971201) := rfl
  have hBridge2 : q11EdgeS000G028082P03LogP2 = N3.frac (2689339259904280551606853306819359989391926401) (15101115623937796763126636728880301658177521820801) := rfl
  have hBridge3 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt4 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge8 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge10 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge9.trans hBridge8
  have hInt11 : (15101115623937796763126636728880301658177521820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58683167745314323238197828447474802164875757303168341831378426372692971201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2689339259904280551606853306819359989391926401 : Int) * (51858839746992802843201 : Int) * (58683167745314323238197828447474802164875757303168341831378426372692971201 : Int) = (139466013704672312088769331264421011232327360615264979876027335249601 : Int) * 15101115623937796763126636728880301658177521820801 * 3886015391623892778830401 := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogP2 * (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (139466013704672312088769331264421011232327360615264979876027335249601) (58683167745314323238197828447474802164875757303168341831378426372692971201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58683167745314323238197828447474802164875757303168341831378426372692971201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58683167745314323238197828447474802164875757303168341831378426372692971201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139466013704672312088769331264421011232327360615264979876027335249601 : Int) * 58683167745314323238197828447474802164875757303168341831378426372692971201 = (139466013704672312088769331264421011232327360615264979876027335249601 : Int) * 58683167745314323238197828447474802164875757303168341831378426372692971201 := rfl
  have hBridge19 : (q11EdgeS000G028082P03LogP2 * (q11EdgeS000G028082P03LogY ^ 2)) = q11EdgeS000G028082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 2 q11EdgeS000G028082P03LogP2 q11EdgeS000G028082P03LogP3 q11EdgeS000G028082P03LogP2_exact hBridge19
theorem q11EdgeS000G028082P03LogP4_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P03LogP4 := by
  have hBridge1 : q11EdgeS000G028082P03LogP4 = N3.frac (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801) (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601) := rfl
  have hBridge2 : q11EdgeS000G028082P03LogP3 = N3.frac (139466013704672312088769331264421011232327360615264979876027335249601) (58683167745314323238197828447474802164875757303168341831378426372692971201) := rfl
  have hBridge3 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt4 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge8 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge10 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge9.trans hBridge8
  have hInt11 : (58683167745314323238197828447474802164875757303168341831378426372692971201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139466013704672312088769331264421011232327360615264979876027335249601 : Int) * (51858839746992802843201 : Int) * (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 : Int) = (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801 : Int) * 58683167745314323238197828447474802164875757303168341831378426372692971201 * 3886015391623892778830401 := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogP3 * (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801) (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801 : Int) * 228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 = (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801 : Int) * 228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 := rfl
  have hBridge19 : (q11EdgeS000G028082P03LogP3 * (q11EdgeS000G028082P03LogY ^ 2)) = q11EdgeS000G028082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 3 q11EdgeS000G028082P03LogP3 q11EdgeS000G028082P03LogP4 q11EdgeS000G028082P03LogP3_exact hBridge19
theorem q11EdgeS000G028082P03LogP5_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P03LogP5 := by
  have hBridge1 : q11EdgeS000G028082P03LogP5 = N3.frac (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001) (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001) := rfl
  have hBridge2 : q11EdgeS000G028082P03LogP4 = N3.frac (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801) (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601) := rfl
  have hBridge3 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt4 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge8 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge10 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge9.trans hBridge8
  have hInt11 : (228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7232545654862503458990695578980949368152899169042716713100035626527401156377945481800812801 : Int) * (51858839746992802843201 : Int) * (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 : Int) = (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001 : Int) * 228043693087538232831580431236810674532372508831149102861928170356785776428652112372976502356281601 * 3886015391623892778830401 := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogP4 * (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001) (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001 : Int) * 886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 = (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001 : Int) * 886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 := rfl
  have hBridge19 : (q11EdgeS000G028082P03LogP4 * (q11EdgeS000G028082P03LogY ^ 2)) = q11EdgeS000G028082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 4 q11EdgeS000G028082P03LogP4 q11EdgeS000G028082P03LogP5 q11EdgeS000G028082P03LogP4_exact hBridge19
theorem q11EdgeS000G028082P03LogP6_exact : (q11EdgeS000G028082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P03LogP6 := by
  have hBridge1 : q11EdgeS000G028082P03LogP6 = N3.frac (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201) (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401) := rfl
  have hBridge2 : q11EdgeS000G028082P03LogP5 = N3.frac (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001) (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001) := rfl
  have hBridge3 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hInt4 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge8 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge10 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge9.trans hBridge8
  have hInt11 : (886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375071426078323684433897696820254398946598101419599233029847285897162119819209757795818630028867207296385556616001 : Int) * (51858839746992802843201 : Int) * (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 : Int) = (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201 : Int) * 886181301300928696459594402686753804442240306336663390345146828365570651297627465865452171353931691966537125331336175752001 * 3886015391623892778830401 := rfl
  have hBridge15 : (q11EdgeS000G028082P03LogP5 * (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201) (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201 : Int) * 3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 = (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201 : Int) * 3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 := rfl
  have hBridge19 : (q11EdgeS000G028082P03LogP5 * (q11EdgeS000G028082P03LogY ^ 2)) = q11EdgeS000G028082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03LogY ^ 2) 5 q11EdgeS000G028082P03LogP5 q11EdgeS000G028082P03LogP6 q11EdgeS000G028082P03LogP5_exact hBridge19
def q11EdgeS000G028082P03LogPositive : QI := ⟨((1269075302053 : Rat) / 1099511627776), ((634537651029 : Rat) / 549755813888)⟩
theorem q11EdgeS000G028082P03LogPositive_exact : logPos q11EdgeS000G028082P03LogArgument q11EdgeS000G028082P03LogK = q11EdgeS000G028082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P03LogArgument q11EdgeS000G028082P03LogK q11EdgeS000G028082P03LogDown q11EdgeS000G028082P03LogUp q11EdgeS000G028082P03LogY q11EdgeS000G028082P03LogH0 q11EdgeS000G028082P03LogP6 q11EdgeS000G028082P03LogPositive
    q11EdgeS000G028082P03LogDown_exact q11EdgeS000G028082P03LogUp_exact q11EdgeS000G028082P03LogY_exact q11EdgeS000G028082P03LogH0_exact q11EdgeS000G028082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03LogDown = N3.frac (871786267425) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P03LogUp = N3.frac (435893133713) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082P03LogY = N3.frac (-227725360351) (1971297895201) := rfl
  have hBridge7 : q11EdgeS000G028082P03LogH0 = N3.frac (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308) (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465) := rfl
  have hBridge8 : q11EdgeS000G028082P03LogP6 = N3.frac (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201) (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871786267425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871786267424 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971297895201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971297895200 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227725360351 : Int) * 1 < (0 : Int) * 1971297895201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227725360350 rfl
  have hBridge16 : q11EdgeS000G028082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082P03LogY) = N3.frac (227725360351) (1971297895201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227725360351) (1971297895201))
  have hInt18 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227725360351 : Int) * (3084387754934625793450691409015339994292290205378248829995512785802868964049217557702945638302599771782921984784045324095027308 : Int) * (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) = (-702393312954699537260897996868118230286994070240829513068072286859986211687742132427499431296623241009396270732666860345056676681485465108 : Int) * 1971297895201 * 3070618209007717933232494605309601932392362661456538647545933760286702306746279169223791773741373312664051139273079848980683465 := rfl
  have hBridge22 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0) = N3.frac (-702393312954699537260897996868118230286994070240829513068072286859986211687742132427499431296623241009396270732666860345056676681485465108) (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-702393312954699537260897996868118230286994070240829513068072286859986211687742132427499431296623241009396270732666860345056676681485465108 : Int) * (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) = (-1404786625909399074521795993736236460573988140481659026136144573719972423375484264854998862593246482018792541465333720690113353362970930216 : Int) * 1 * 6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) = N3.frac (-1404786625909399074521795993736236460573988140481659026136144573719972423375484264854998862593246482018792541465333720690113353362970930216) (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6788586508054114586420481371442356310816288027038121781997742059339216044258264129735951755448732274282300116409019218300839531337034746468439125368223837757601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227725360351 : Int) * (19450768978671845173587788840782018181468696217705161663695407107051967543019584984546580203184979167819804585687330151274822748970659201 : Int) * (6788586508054114586420481371442356310816288027038121781997742059339216044258264129735951755448732274282300116409019218300839531337034746468439125368223837757601 : Int) = (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * 1971297895201 * 3443714176624699351651728315653864643004583147385849853694074095659046575013359798752418611951846138038908139078187714671162777601470034629415382401 := rfl
  have hBridge32 : ((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) = N3.frac (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551) (6788586508054114586420481371442356310816288027038121781997742059339216044258264129735951755448732274282300116409019218300839531337034746468439125368223837757601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971297895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227725360351 : Int) * (-227725360351 : Int) * (3886015391623892778830401 : Int) = (51858839746992802843201 : Int) * 1971297895201 * 1971297895201 := rfl
  have hBridge37 : (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) = N3.frac (51858839746992802843201) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082P03LogY ^ 2) = (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogY) := pow_two q11EdgeS000G028082P03LogY
  have hBridge39 : (q11EdgeS000G028082P03LogY ^ 2) = N3.frac (51858839746992802843201) (3886015391623892778830401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3886015391623892778830401 - (51858839746992802843201 : Int) * 1) * (3886015391623892778830401 : Int) = (3834156551876899975987200 : Int) * 1 * 3886015391623892778830401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2)) = N3.frac (3834156551876899975987200) (3886015391623892778830401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6788586508054114586420481371442356310816288027038121781997742059339216044258264129735951755448732274282300116409019218300839531337034746468439125368223837757601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3886015391623892778830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6697992883389477974747505526059536692885061965543952122249584658708198833286733620137942470387998377838494315318762501743581355884321701056172796856067371827200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3834156551876899975987200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * 3886015391623892778830401 * (6697992883389477974747505526059536692885061965543952122249584658708198833286733620137942470387998377838494315318762501743581355884321701056172796856067371827200 : Int) = (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * 6788586508054114586420481371442356310816288027038121781997742059339216044258264129735951755448732274282300116409019218300839531337034746468439125368223837757601 * (3834156551876899975987200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))) = N3.frac (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551) (6697992883389477974747505526059536692885061965543952122249584658708198833286733620137942470387998377838494315318762501743581355884321701056172796856067371827200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6697992883389477974747505526059536692885061965543952122249584658708198833286733620137942470387998377838494315318762501743581355884321701056172796856067371827200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * (3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 : Int) = (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * 1 * 6697992883389477974747505526059536692885061965543952122249584658708198833286733620137942470387998377838494315318762501743581355884321701056172796856067371827200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2)))) = N3.frac (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551) (3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G028082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G028082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435893133713 : Int) * 1099511627776 - (871786267425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G028082P03LogUp - q11EdgeS000G028082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871786267425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871786267425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871786267425 : Int) = (1 : Int) * 1099511627776 * (871786267425 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082P03LogUp - q11EdgeS000G028082P03LogDown) / q11EdgeS000G028082P03LogDown) = N3.frac (1) (871786267425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1404786625909399074521795993736236460573988140481659026136144573719972423375484264854998862593246482018792541465333720690113353362970930216 : Int) * 3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 - (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * 6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465) * (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 : Int) = (-59846353841669579176281596664852633133321604530901704430474916801858584544597181349093376635008791359752726489691229766381117753861187523442205364994633959714707 : Int) * 6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 * 3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) = N3.frac (-59846353841669579176281596664852633133321604530901704430474916801858584544597181349093376635008791359752726489691229766381117753861187523442205364994633959714707) (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4918531913957498589091853385034411672135827744931071409351520716862977124815735709673133566092261076865807173533866049139554637938430509389164975718662144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59846353841669579176281596664852633133321604530901704430474916801858584544597181349093376635008791359752726489691229766381117753861187523442205364994633959714707 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200) * (4918531913957498589091853385034411672135827744931071409351520716862977124815735709673133566092261076865807173533866049139554637938430509389164975718662144000000000000000000000 : Int) = (5677054445520287533300106173270758580647936114233926017782025629282624589286682437266599066215394979462170200945261614959616836676819669968698476131032412670191676336738985721 : Int) * 257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogK : Rat) * L2.lo)) = N3.frac (5677054445520287533300106173270758580647936114233926017782025629282624589286682437266599066215394979462170200945261614959616836676819669968698476131032412670191676336738985721) (4918531913957498589091853385034411672135827744931071409351520716862977124815735709673133566092261076865807173533866049139554637938430509389164975718662144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1404786625909399074521795993736236460573988140481659026136144573719972423375484264854998862593246482018792541465333720690113353362970930216 : Int) * 3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 + (4429433374772098175533359361300381655015992556603058686137747257757055742017691085256338743115022178902193102310049515714166352542995780873738739551 : Int) * 6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465) * (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 : Int) = (-59846353840987446436566693545820495791681345756029241576758045764193371466902594764822652207879315193313013074140292028625370128441205905150584014740078193823853 : Int) * 6053103212382778660545518465625405528280226817016737164846210405619343539598211589029211620508667632185836888866848415456428259860923551465 * 3348996441694738987373752763029768346442530982771976061124792329354099416643366810068971235193999188919247157659381250871790677942160850528086398428033685913600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) = N3.frac (-59846353840987446436566693545820495791681345756029241576758045764193371466902594764822652207879315193313013074140292028625370128441205905150584014740078193823853) (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871786267425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28652525112277211336419884750365795852897209519271350745178778817807295009059916041701198345548659727420225682196928479680875800171820610073628075439843757260800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59846353840987446436566693545820495791681345756029241576758045764193371466902594764822652207879315193313013074140292028625370128441205905150584014740078193823853 : Int) * 871786267425 + (1 : Int) * 257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200) * (28652525112277211336419884750365795852897209519271350745178778817807295009059916041701198345548659727420225682196928479680875800171820610073628075439843757260800 : Int) = (-6649594871187960925711641882352172026452091970253819427593103554162935535592695647288165410074136374504016465356913370259061786550743649935236983477559418773061 : Int) * 257872726010494902027778962753292162676074885673442156706609009360265655081539244375310785109937937546782031139772356317127882201546385490662652678958593815347200 * 871786267425 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogUp - q11EdgeS000G028082P03LogDown) / q11EdgeS000G028082P03LogDown)) = N3.frac (-6649594871187960925711641882352172026452091970253819427593103554162935535592695647288165410074136374504016465356913370259061786550743649935236983477559418773061) (28652525112277211336419884750365795852897209519271350745178778817807295009059916041701198345548659727420225682196928479680875800171820610073628075439843757260800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28652525112277211336419884750365795852897209519271350745178778817807295009059916041701198345548659727420225682196928479680875800171820610073628075439843757260800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (546503545995277621010205931670490185792869749436785712150168968540330791646192856630348174010251230762867463725985116571061626437603389932129441746518016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6649594871187960925711641882352172026452091970253819427593103554162935535592695647288165410074136374504016465356913370259061786550743649935236983477559418773061 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 28652525112277211336419884750365795852897209519271350745178778817807295009059916041701198345548659727420225682196928479680875800171820610073628075439843757260800) * (546503545995277621010205931670490185792869749436785712150168968540330791646192856630348174010251230762867463725985116571061626437603389932129441746518016000000000000000000000 : Int) = (630783827282104453767728109810897026427338595220929409257209353761189602967304133752575955660710531398335412137811062002262295498203028571900742728929231684242733140906308751 : Int) * 28652525112277211336419884750365795852897209519271350745178778817807295009059916041701198345548659727420225682196928479680875800171820610073628075439843757260800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogUp - q11EdgeS000G028082P03LogDown) / q11EdgeS000G028082P03LogDown)) + ((q11EdgeS000G028082P03LogK : Rat) * L2.hi)) = N3.frac (630783827282104453767728109810897026427338595220929409257209353761189602967304133752575955660710531398335412137811062002262295498203028571900742728929231684242733140906308751) (546503545995277621010205931670490185792869749436785712150168968540330791646192856630348174010251230762867463725985116571061626437603389932129441746518016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4918531913957498589091853385034411672135827744931071409351520716862977124815735709673133566092261076865807173533866049139554637938430509389164975718662144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269075302053 : Int) * 4918531913957498589091853385034411672135827744931071409351520716862977124815735709673133566092261076865807173533866049139554637938430509389164975718662144000000000000000000000 ≤ (5677054445520287533300106173270758580647936114233926017782025629282624589286682437266599066215394979462170200945261614959616836676819669968698476131032412670191676336738985721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4055728414294378112421566375607210694622990566978958199319508031764379596939049082501276710019557354740368401796817708175181854293570373352559576562435050934022901735930986496 rfl
  have hInt115 : (5677054445520287533300106173270758580647936114233926017782025629282624589286682437266599066215394979462170200945261614959616836676819669968698476131032412670191676336738985721 : Int) * 1099511627776 < ((1269075302053 : Int)+1) * 4918531913957498589091853385034411672135827744931071409351520716862977124815735709673133566092261076865807173533866049139554637938430509389164975718662144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862803499663120476670287009427200977512837177952113210032012685098597527876686627171856856072703722125438771737048340964372783644860136036605399156227093065977098264069013503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogK : Rat) * L2.lo))) = N3.frac (1269075302053) 1099511627776 := root129_rdn_cert (1269075302053 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (546503545995277621010205931670490185792869749436785712150168968540330791646192856630348174010251230762867463725985116571061626437603389932129441746518016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269075302058 : Int)-1) * 546503545995277621010205931670490185792869749436785712150168968540330791646192856630348174010251230762867463725985116571061626437603389932129441746518016000000000000000000000 < (630783827282104453767728109810897026427338595220929409257209353761189602967304133752575955660710531398335412137811062002262295498203028571900742728929231684242733140906308751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543366337914608021070629941500921315526535841826800923270178537657596006513608116448660251687689388956416327340288641276309886739298278503239071458402653657076706719643467775 rfl
  have hInt119 : (630783827282104453767728109810897026427338595220929409257209353761189602967304133752575955660710531398335412137811062002262295498203028571900742728929231684242733140906308751 : Int) * 1099511627776 ≤ (1269075302058 : Int) * 546503545995277621010205931670490185792869749436785712150168968540330791646192856630348174010251230762867463725985116571061626437603389932129441746518016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3137208080669599939575990169568870266333907609984788879990430882734785132584740181687922322561841806451136385696475294751739698305111428890370288115362342923293280356532224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogUp - q11EdgeS000G028082P03LogDown) / q11EdgeS000G028082P03LogDown)) + ((q11EdgeS000G028082P03LogK : Rat) * L2.hi))) = N3.frac (1269075302058) 1099511627776 := root129_rup_cert (1269075302058 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082P03LogPositive.lo = N3.frac (1269075302053) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G028082P03LogPositive.hi = N3.frac (634537651029) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269075302053 : Int) * 1099511627776 = (1269075302053 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogK : Rat) * L2.lo))) = q11EdgeS000G028082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269075302058 : Int) * 549755813888 = (634537651029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082P03LogY * q11EdgeS000G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P03LogY) * q11EdgeS000G028082P03LogP6) / ((1 : Rat) - (q11EdgeS000G028082P03LogY ^ 2))))) + ((q11EdgeS000G028082P03LogUp - q11EdgeS000G028082P03LogDown) / q11EdgeS000G028082P03LogDown)) + ((q11EdgeS000G028082P03LogK : Rat) * L2.hi))) = q11EdgeS000G028082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082P03LogValue : QI := ⟨((1269075302053 : Rat) / 1099511627776), ((634537651029 : Rat) / 549755813888)⟩
theorem q11EdgeS000G028082P03LogValue_exact : logI q11EdgeS000G028082P03LogArgument = q11EdgeS000G028082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P03LogArgument q11EdgeS000G028082P03LogK q11EdgeS000G028082P03LogPositive q11EdgeS000G028082P03LogValue q11EdgeS000G028082P03LogK_exact q11EdgeS000G028082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03LogArgument = N3.frac (4960269598015960754597168240519161898968321) (1563994038363513579201598047135280876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563994038363513579201598047135280876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563994038363513579201598047135280876562499 rfl
  have hInt7 : (0 : Int) * 1563994038363513579201598047135280876562500 < (4960269598015960754597168240519161898968321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4960269598015960754597168240519161898968320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P03LogPositive.lo = N3.frac (1269075302053) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G028082P03LogPositive.hi = N3.frac (634537651029) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G028082P03LogValue.lo = N3.frac (1269075302053) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G028082P03LogValue.hi = N3.frac (634537651029) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269075302053 : Int) * 1099511627776 = (1269075302053 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G028082P03LogPositive.lo = q11EdgeS000G028082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634537651029 : Int) * 549755813888 = (634537651029 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G028082P03LogPositive.hi = q11EdgeS000G028082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P03AtanMagnitude : Rat := ((2226286839274570698111 : Rat) / 62582004512500000000)
def q11EdgeS000G028082P03AtanReduced : Rat := ((62582004512500000000 : Rat) / 2226286839274570698111)
def q11EdgeS000G028082P03AtanRatio : Rat := ((62582004512500000000 : Rat) / 2226286839274570698111)
def q11EdgeS000G028082P03AtanDown : Rat := ((30907805965 : Rat) / 1099511627776)
def q11EdgeS000G028082P03AtanUp : Rat := ((15453902983 : Rat) / 549755813888)
def q11EdgeS000G028082P03AtanIndex : Nat := 0
theorem q11EdgeS000G028082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P03AtanArgument = q11EdgeS000G028082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P03AtanArgument = N3.frac (2226286839274570698111) (62582004512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (62582004512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62582004512499999999 rfl
  have hInt5 : (0 : Int) * 62582004512500000000 ≤ (2226286839274570698111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226286839274570698111 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P03AtanMagnitude = N3.frac (2226286839274570698111) (62582004512500000000) := rfl
  have hInt8 : (62582004512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62582004512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226286839274570698111 : Int) * 62582004512500000000 = (2226286839274570698111 : Int) * 62582004512500000000 := rfl
  have hBridge11 : q11EdgeS000G028082P03AtanArgument = q11EdgeS000G028082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P03AtanMagnitude = q11EdgeS000G028082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P03AtanMagnitude = N3.frac (2226286839274570698111) (62582004512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (62582004512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62582004512499999999 rfl
  have hInt5 : (1 : Int) * 62582004512500000000 < (2226286839274570698111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163704834762070698110 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (62582004512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 62582004512500000000 * (2226286839274570698111 : Int) = (62582004512500000000 : Int) * 1 * (2226286839274570698111 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P03AtanMagnitude) = N3.frac (62582004512500000000) (2226286839274570698111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P03AtanReduced = N3.frac (62582004512500000000) (2226286839274570698111) := rfl
  have hInt14 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (62582004512500000000 : Int) * 2226286839274570698111 = (62582004512500000000 : Int) * 2226286839274570698111 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P03AtanMagnitude) = q11EdgeS000G028082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P03AtanIndex_exact : atIdx q11EdgeS000G028082P03AtanReduced = q11EdgeS000G028082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P03AtanReduced = N3.frac (62582004512500000000) (2226286839274570698111) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226286839274570698111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226286839274570698110 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (62582004512500000000 : Int) * 8 < (1 : Int) * 2226286839274570698111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1725630803174570698110 rfl
  have hBridge13 : q11EdgeS000G028082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P03AtanIndex]
theorem q11EdgeS000G028082P03AtanRatio_exact : (q11EdgeS000G028082P03AtanReduced - (q11EdgeS000G028082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P03AtanReduced * ((q11EdgeS000G028082P03AtanIndex : Rat) / 4)) = q11EdgeS000G028082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P03AtanReduced = N3.frac (62582004512500000000) (2226286839274570698111) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((62582004512500000000 : Int) * 1 - (0 : Int) * 2226286839274570698111) * (2226286839274570698111 : Int) = (62582004512500000000 : Int) * 2226286839274570698111 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P03AtanReduced - ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (62582004512500000000) (2226286839274570698111) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62582004512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226286839274570698111 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P03AtanReduced * ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P03AtanReduced * ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (62582004512500000000 : Int) * 1 * (2226286839274570698111 : Int) = (62582004512500000000 : Int) * 2226286839274570698111 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P03AtanReduced - ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P03AtanReduced * ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (62582004512500000000) (2226286839274570698111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P03AtanRatio = N3.frac (62582004512500000000) (2226286839274570698111) := rfl
  have hInt35 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226286839274570698111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (62582004512500000000 : Int) * 2226286839274570698111 = (62582004512500000000 : Int) * 2226286839274570698111 := rfl
  have hBridge38 : ((q11EdgeS000G028082P03AtanReduced - ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P03AtanReduced * ((q11EdgeS000G028082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P03AtanDown_exact : rdn q11EdgeS000G028082P03AtanRatio = q11EdgeS000G028082P03AtanDown := by
  have hBridge1 : q11EdgeS000G028082P03AtanRatio = N3.frac (62582004512500000000) (2226286839274570698111) := rfl
  have hInt2 : 0 < (2226286839274570698111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30907805965 : Int) * 2226286839274570698111 ≤ (62582004512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292279843310619967885 rfl
  have hInt4 : (62582004512500000000 : Int) * 1099511627776 < ((30907805965 : Int)+1) * 2226286839274570698111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1934006995963950730225 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P03AtanRatio) = N3.frac (30907805965) 1099511627776 := root129_rdn_cert (30907805965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30907805965 : Int) * 1099511627776 = (30907805965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P03AtanRatio) = q11EdgeS000G028082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P03AtanUp_exact : rup q11EdgeS000G028082P03AtanRatio = q11EdgeS000G028082P03AtanUp := by
  have hBridge1 : q11EdgeS000G028082P03AtanRatio = N3.frac (62582004512500000000) (2226286839274570698111) := rfl
  have hInt2 : 0 < (2226286839274570698111 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30907805966 : Int)-1) * 2226286839274570698111 < (62582004512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292279843310619967884 rfl
  have hInt4 : (62582004512500000000 : Int) * 1099511627776 ≤ (30907805966 : Int) * 2226286839274570698111 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1934006995963950730226 rfl
  have hBridge5 : (rup q11EdgeS000G028082P03AtanRatio) = N3.frac (30907805966) 1099511627776 := root129_rup_cert (30907805966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P03AtanUp = N3.frac (15453902983) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30907805966 : Int) * 549755813888 = (15453902983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P03AtanRatio) = q11EdgeS000G028082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P03AtanH0 : Rat := ((1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G028082P03AtanH1 : Rat := ((493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G028082P03AtanH2 : Rat := ((1223734340419857181236616682573752228275452812873881440619834042375981260893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G028082P03AtanH3 : Rat := ((144599794003188145004834422406997963184231181082799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G028082P03AtanH4 : Rat := ((13289586383534790115536911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P03AtanP1 : Rat := ((955292469570089581225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082P03AtanP2 : Rat := ((912583702417320528524214719671295872500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082P03AtanP3 : Rat := ((871784338771657856802132286133900339280021093900077299800765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082P03AtanP4 : Rat := ((832809013917704629856605354568776732399876151859918326448188071835125376090625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082P03AtanP5 : Rat := ((795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082P03AtanP6 : Rat := ((760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082P03AtanH6_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 6 0 = q11EdgeS000G028082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P03AtanH5_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 5 1 = q11EdgeS000G028082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-955292469570089581225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH6)) = q11EdgeS000G028082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P03AtanDown ^ 2) 5 0 q11EdgeS000G028082P03AtanH6 q11EdgeS000G028082P03AtanH5 q11EdgeS000G028082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4822e6c38ca11957 : q11EdgeS000G028082P03AtanH4 = N3.frac (13289586383534790115536911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanH4_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 4 2 = q11EdgeS000G028082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH4 = N3.frac (13289586383534790115536911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4822e6c38ca11957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955292469570089581225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-955292469570089581225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH5) = N3.frac (-955292469570089581225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-955292469570089581225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289586383534790115536911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH5)) = N3.frac (13289586383534790115536911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289586383534790115536911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289586383534790115536911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH5)) = q11EdgeS000G028082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P03AtanDown ^ 2) 4 1 q11EdgeS000G028082P03AtanH5 q11EdgeS000G028082P03AtanH4 q11EdgeS000G028082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9da690c46d0a5407 : q11EdgeS000G028082P03AtanH3 = N3.frac (144599794003188145004834422406997963184231181082799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanH3_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 3 3 = q11EdgeS000G028082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH3 = N3.frac (144599794003188145004834422406997963184231181082799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9da690c46d0a5407
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P03AtanH4 = N3.frac (13289586383534790115536911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4822e6c38ca11957
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-955292469570089581225 : Int) * (13289586383534790115536911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12695441795891985332910861702007965958020095975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH4) = N3.frac (-12695441795891985332910861702007965958020095975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12695441795891985332910861702007965958020095975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144599794003188145004834422406997963184231181082799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH4)) = N3.frac (144599794003188145004834422406997963184231181082799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144599794003188145004834422406997963184231181082799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144599794003188145004834422406997963184231181082799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH4)) = q11EdgeS000G028082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P03AtanDown ^ 2) 3 2 q11EdgeS000G028082P03AtanH4 q11EdgeS000G028082P03AtanH3 q11EdgeS000G028082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0dab9e5174311220 : q11EdgeS000G028082P03AtanH2 = N3.frac (1223734340419857181236616682573752228275452812873881440619834042375981260893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanH2_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 2 4 = q11EdgeS000G028082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH2 = N3.frac (1223734340419857181236616682573752228275452812873881440619834042375981260893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0dab9e5174311220
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P03AtanH3 = N3.frac (144599794003188145004834422406997963184231181082799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9da690c46d0a5407
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-955292469570089581225 : Int) * (144599794003188145004834422406997963184231181082799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-138135094312631832921697088218060638598705532184499471687811023960848775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH3) = N3.frac (-138135094312631832921697088218060638598705532184499471687811023960848775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-138135094312631832921697088218060638598705532184499471687811023960848775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223734340419857181236616682573752228275452812873881440619834042375981260893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH3)) = N3.frac (1223734340419857181236616682573752228275452812873881440619834042375981260893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223734340419857181236616682573752228275452812873881440619834042375981260893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223734340419857181236616682573752228275452812873881440619834042375981260893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH3)) = q11EdgeS000G028082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P03AtanDown ^ 2) 2 3 q11EdgeS000G028082P03AtanH3 q11EdgeS000G028082P03AtanH2 q11EdgeS000G028082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_961028844f4de816 : q11EdgeS000G028082P03AtanH1 = N3.frac (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanH1_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 1 5 = q11EdgeS000G028082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH1 = N3.frac (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_961028844f4de816
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P03AtanH2 = N3.frac (1223734340419857181236616682573752228275452812873881440619834042375981260893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0dab9e5174311220
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-955292469570089581225 : Int) * (1223734340419857181236616682573752228275452812873881440619834042375981260893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-233804840031482012190303199005592154589565618539549737012303502386972531732665835167587567906785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH2) = N3.frac (-233804840031482012190303199005592154589565618539549737012303502386972531732665835167587567906785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-233804840031482012190303199005592154589565618539549737012303502386972531732665835167587567906785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH2)) = N3.frac (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH2)) = q11EdgeS000G028082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P03AtanDown ^ 2) 1 4 q11EdgeS000G028082P03AtanH2 q11EdgeS000G028082P03AtanH1 q11EdgeS000G028082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c0fa1a0d850fe57 : q11EdgeS000G028082P03AtanH0 = N3.frac (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanH0_exact : hsum (-q11EdgeS000G028082P03AtanDown ^ 2) 0 6 = q11EdgeS000G028082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge8 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (-955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P03AtanH0 = N3.frac (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c0fa1a0d850fe57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P03AtanH1 = N3.frac (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_961028844f4de816
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-955292469570089581225 : Int) * (493179200457698747021059710926160946318635179045847240120754307904545784123595301220136654514442271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-471130376345837289957764333263521713957720111684704908847591189136282600263387569804242756122466990130967998988827961975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH1) = N3.frac (-471130376345837289957764333263521713957720111684704908847591189136282600263387569804242756122466990130967998988827961975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-471130376345837289957764333263521713957720111684704908847591189136282600263387569804242756122466990130967998988827961975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH1)) = N3.frac (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P03AtanDown ^ 2)) * q11EdgeS000G028082P03AtanH1)) = q11EdgeS000G028082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P03AtanDown ^ 2) 0 5 q11EdgeS000G028082P03AtanH1 q11EdgeS000G028082P03AtanH0 q11EdgeS000G028082P03AtanH1_exact hBridge33
theorem q11EdgeS000G028082P03AtanP0_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c77708814f31256e : q11EdgeS000G028082P03AtanP1 = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanP1_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP1 = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c77708814f31256e
  have hBridge2 : q11EdgeS000G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge10 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (955292469570089581225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03AtanP0 * (q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (955292469570089581225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (955292469570089581225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P03AtanP0 * (q11EdgeS000G028082P03AtanDown ^ 2)) = q11EdgeS000G028082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03AtanDown ^ 2) 0 q11EdgeS000G028082P03AtanP0 q11EdgeS000G028082P03AtanP1 q11EdgeS000G028082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6aadef595a31167d : q11EdgeS000G028082P03AtanP2 = N3.frac (912583702417320528524214719671295872500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanP2_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP2 = N3.frac (912583702417320528524214719671295872500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aadef595a31167d
  have hBridge2 : q11EdgeS000G028082P03AtanP1 = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c77708814f31256e
  have hBridge3 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge10 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (955292469570089581225 : Int) * (955292469570089581225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (912583702417320528524214719671295872500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03AtanP1 * (q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (912583702417320528524214719671295872500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (912583702417320528524214719671295872500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (912583702417320528524214719671295872500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P03AtanP1 * (q11EdgeS000G028082P03AtanDown ^ 2)) = q11EdgeS000G028082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03AtanDown ^ 2) 1 q11EdgeS000G028082P03AtanP1 q11EdgeS000G028082P03AtanP2 q11EdgeS000G028082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dc4d6f43121324de : q11EdgeS000G028082P03AtanP3 = N3.frac (871784338771657856802132286133900339280021093900077299800765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanP3_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP3 = N3.frac (871784338771657856802132286133900339280021093900077299800765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc4d6f43121324de
  have hBridge2 : q11EdgeS000G028082P03AtanP2 = N3.frac (912583702417320528524214719671295872500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6aadef595a31167d
  have hBridge3 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge10 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (912583702417320528524214719671295872500625 : Int) * (955292469570089581225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (871784338771657856802132286133900339280021093900077299800765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03AtanP2 * (q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (871784338771657856802132286133900339280021093900077299800765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871784338771657856802132286133900339280021093900077299800765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (871784338771657856802132286133900339280021093900077299800765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P03AtanP2 * (q11EdgeS000G028082P03AtanDown ^ 2)) = q11EdgeS000G028082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03AtanDown ^ 2) 2 q11EdgeS000G028082P03AtanP2 q11EdgeS000G028082P03AtanP3 q11EdgeS000G028082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd8c73e0e54e1714 : q11EdgeS000G028082P03AtanP4 = N3.frac (832809013917704629856605354568776732399876151859918326448188071835125376090625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanP4_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP4 = N3.frac (832809013917704629856605354568776732399876151859918326448188071835125376090625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd8c73e0e54e1714
  have hBridge2 : q11EdgeS000G028082P03AtanP3 = N3.frac (871784338771657856802132286133900339280021093900077299800765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc4d6f43121324de
  have hBridge3 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge10 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871784338771657856802132286133900339280021093900077299800765625 : Int) * (955292469570089581225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (832809013917704629856605354568776732399876151859918326448188071835125376090625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03AtanP3 * (q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (832809013917704629856605354568776732399876151859918326448188071835125376090625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832809013917704629856605354568776732399876151859918326448188071835125376090625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (832809013917704629856605354568776732399876151859918326448188071835125376090625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P03AtanP3 * (q11EdgeS000G028082P03AtanDown ^ 2)) = q11EdgeS000G028082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03AtanDown ^ 2) 3 q11EdgeS000G028082P03AtanP3 q11EdgeS000G028082P03AtanP4 q11EdgeS000G028082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6db39f6c2d164b18 : q11EdgeS000G028082P03AtanP5 = N3.frac (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanP5_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP5 = N3.frac (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6db39f6c2d164b18
  have hBridge2 : q11EdgeS000G028082P03AtanP4 = N3.frac (832809013917704629856605354568776732399876151859918326448188071835125376090625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd8c73e0e54e1714
  have hBridge3 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge10 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (832809013917704629856605354568776732399876151859918326448188071835125376090625390625 : Int) * (955292469570089581225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03AtanP4 * (q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P03AtanP4 * (q11EdgeS000G028082P03AtanDown ^ 2)) = q11EdgeS000G028082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03AtanDown ^ 2) 4 q11EdgeS000G028082P03AtanP4 q11EdgeS000G028082P03AtanP5 q11EdgeS000G028082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7355bb08dd702b93 : q11EdgeS000G028082P03AtanP6 = N3.frac (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanP6_exact : (q11EdgeS000G028082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P03AtanP6 = N3.frac (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7355bb08dd702b93
  have hBridge2 : q11EdgeS000G028082P03AtanP5 = N3.frac (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6db39f6c2d164b18
  have hBridge3 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907805965 : Int) * (30907805965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955292469570089581225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P03AtanDown ^ 2) = (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanDown) := pow_two q11EdgeS000G028082P03AtanDown
  have hBridge10 : (q11EdgeS000G028082P03AtanDown ^ 2) = N3.frac (955292469570089581225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795576179585675160653197074172822933390236552238849604866722927307276660982693940065120959714758291015625 : Int) * (955292469570089581225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P03AtanP5 * (q11EdgeS000G028082P03AtanDown ^ 2)) = N3.frac (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P03AtanP5 * (q11EdgeS000G028082P03AtanDown ^ 2)) = q11EdgeS000G028082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P03AtanDown ^ 2) 5 q11EdgeS000G028082P03AtanP5 q11EdgeS000G028082P03AtanP6 q11EdgeS000G028082P03AtanP5_exact hBridge19
def q11EdgeS000G028082P03AtanSeries : QI := ⟨((869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Rat) / (9009 * 2 ^ 520)), ((869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G028082P03AtanShifted : QI := ⟨((869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Rat) / (9009 * 2 ^ 520)), ((869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G028082P03AtanPositive : QI := ⟨((4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G028082P03AtanValue : QI := ⟨((1696209157465 : Rat) / 1099511627776), ((1696209157467 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e8bc0ec443c0bad : q11EdgeS000G028082P03AtanSeries.lo = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fca5deddefb28536 : q11EdgeS000G028082P03AtanSeries.hi = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanSeries_exact : atser q11EdgeS000G028082P03AtanRatio = q11EdgeS000G028082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P03AtanRatio q11EdgeS000G028082P03AtanDown q11EdgeS000G028082P03AtanUp q11EdgeS000G028082P03AtanH0 q11EdgeS000G028082P03AtanP6 q11EdgeS000G028082P03AtanSeries
    q11EdgeS000G028082P03AtanDown_exact q11EdgeS000G028082P03AtanUp_exact q11EdgeS000G028082P03AtanH0_exact q11EdgeS000G028082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03AtanDown = N3.frac (30907805965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P03AtanUp = N3.frac (15453902983) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G028082P03AtanH0 = N3.frac (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c0fa1a0d850fe57
  have hBridge7 : q11EdgeS000G028082P03AtanP6 = N3.frac (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7355bb08dd702b93
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30907805965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30907805965 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (30907805965 : Int) * (1789028035137881815341594221864823707196528394318967189482799342893532519457407560308539987067013050194949930178125184947593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (55294931375986853169679954403163131600962273733223646211735750795182804764807139955940389452710848807548317864835791103839943137792245 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanH0) = N3.frac (55294931375986853169679954403163131600962273733223646211735750795182804764807139955940389452710848807548317864835791103839943137792245) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30907805965 : Int) * (760007933327536712304947232075797870210761505854814142322339768580502638702945128830987707653631040715293573405319336181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) = N3.frac (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) / (13 : Rat)) = N3.frac (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((55294931375986853169679954403163131600962273733223646211735750795182804764807139955940389452710848807548317864835791103839943137792245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanH0) - ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) / (13 : Rat))) = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((55294931375986853169679954403163131600962273733223646211735750795182804764807139955940389452710848807548317864835791103839943137792245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23490177735148161495335336958562584745034470277851806972036772052089179039201127315950095347458573634129308574823094341564752432861328125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (869017113045244558716070470104715396873777152574689741221570105518816955458284773986538928614221204638104062146972983562190824806351996946797276807952583657185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanH0) + ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) / (13 : Rat))) = N3.frac (869017113045244558716070470104715396873777152574689741221570105518816955458284773986538928614221204638104062146972983562190824806351996946797276807952583657185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15453902983 : Int) * 1099511627776 - (30907805965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082P03AtanUp - q11EdgeS000G028082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((869017113045244558716070470104715396873777152574689741221570105518816955458284773986538928614221204638104062146972983562190824806351996946797276807952583657185 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanH0) + ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P03AtanUp - q11EdgeS000G028082P03AtanDown)) = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P03AtanSeries.lo = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e8bc0ec443c0bad
  have hBridge52 : q11EdgeS000G028082P03AtanSeries.hi = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fca5deddefb28536
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanH0) - ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) / (13 : Rat))) = q11EdgeS000G028082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanH0) + ((q11EdgeS000G028082P03AtanDown * q11EdgeS000G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P03AtanUp - q11EdgeS000G028082P03AtanDown)) = q11EdgeS000G028082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a6c05c9bfd92ace : q11EdgeS000G028082P03AtanShifted.lo = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14006dd612e9c5e1 : q11EdgeS000G028082P03AtanShifted.hi = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanShifted_exact : atanS q11EdgeS000G028082P03AtanReduced = q11EdgeS000G028082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P03AtanReduced q11EdgeS000G028082P03AtanRatio q11EdgeS000G028082P03AtanIndex q11EdgeS000G028082P03AtanSeries q11EdgeS000G028082P03AtanShifted
    q11EdgeS000G028082P03AtanIndex_exact q11EdgeS000G028082P03AtanRatio_exact q11EdgeS000G028082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03AtanSeries.lo = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e8bc0ec443c0bad
  have hBridge5 : q11EdgeS000G028082P03AtanSeries.hi = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fca5deddefb28536
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P03AtanSeries.lo) = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P03AtanSeries.hi) = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P03AtanShifted.lo = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a6c05c9bfd92ace
  have hBridge17 : q11EdgeS000G028082P03AtanShifted.hi = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14006dd612e9c5e1
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P03AtanSeries.lo) = q11EdgeS000G028082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P03AtanSeries.hi) = q11EdgeS000G028082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_588cb6b1e5bdbb39 : q11EdgeS000G028082P03AtanPositive.lo = N3.frac (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0637c395031357c3 : q11EdgeS000G028082P03AtanPositive.hi = N3.frac (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P03AtanPositive_exact : atanP q11EdgeS000G028082P03AtanMagnitude = q11EdgeS000G028082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P03AtanMagnitude q11EdgeS000G028082P03AtanReduced q11EdgeS000G028082P03AtanShifted q11EdgeS000G028082P03AtanPositive
    q11EdgeS000G028082P03AtanReduced_exact q11EdgeS000G028082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03AtanMagnitude = N3.frac (2226286839274570698111) (62582004512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (62582004512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62582004512499999999 rfl
  have hInt7 : (1 : Int) * 62582004512500000000 < (2226286839274570698111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163704834762070698110 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P03AtanShifted.lo = N3.frac (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a6c05c9bfd92ace
  have hBridge24 : q11EdgeS000G028082P03AtanShifted.hi = N3.frac (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14006dd612e9c5e1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (869017113073368391405867244117232206316983787823178861888838830616907100507549747981566197085885042320603061315151864384663577072017087759691984970276951852769 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P03AtanShifted.hi) = N3.frac (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (869017113045244558683513083763800045041242375550121998764952329713714350995041807922343326465888442178197229995395400505287603121647188189388529936006782875935 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P03AtanShifted.lo) = N3.frac (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P03AtanPositive.lo = N3.frac (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_588cb6b1e5bdbb39
  have hBridge46 : q11EdgeS000G028082P03AtanPositive.hi = N3.frac (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0637c395031357c3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P03AtanShifted.hi) = q11EdgeS000G028082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P03AtanShifted.lo) = q11EdgeS000G028082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P03AtanValue_exact : atanI q11EdgeS000G028082P03AtanArgument = q11EdgeS000G028082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P03AtanArgument q11EdgeS000G028082P03AtanMagnitude q11EdgeS000G028082P03AtanPositive q11EdgeS000G028082P03AtanValue
    q11EdgeS000G028082P03AtanMagnitude_exact q11EdgeS000G028082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03AtanArgument = N3.frac (2226286839274570698111) (62582004512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (62582004512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62582004512499999999 rfl
  have hInt7 : (0 : Int) * 62582004512500000000 ≤ (2226286839274570698111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226286839274570698111 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P03AtanPositive.lo = N3.frac (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_588cb6b1e5bdbb39
  have hBridge10 : q11EdgeS000G028082P03AtanPositive.hi = N3.frac (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0637c395031357c3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696209157465 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 441336875938915280377490250629153086052602369797546227358011436288446370267858595184227056295497106639488527943221325064684785026357953533350967044335089600112748749737951232 rfl
  have hInt13 : (4549398665566541639926987062430185689776371965101221922191490140088007479631920403689372728666766082441748067634572768045800918825892543371916437591764386700404041899310061807 : Int) * 1099511627776 < ((1696209157465 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2507660722714718930317392347242830990179370449482650841487485757229360566913112711310110969880909948537745285787297542907519041395830197068392703460933748799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P03AtanPositive.lo) = N3.frac (1696209157465) 1099511627776 := root129_rdn_cert (1696209157465 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696209157467 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 441336895565090424374518332040408287681121107839430851131925073095274790104873272721018218693118766100731193916211576749743637453214677090674225403646174905878453218101428223 rfl
  have hInt17 : (4549398665569223737636353533306280872059908997516646988363120747449864926836090129423962235480585043449470558024068052516726453086040069845481018033143341309998644346074687249 : Int) * 1099511627776 ≤ (1696209157467 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2507660703088543786320364265831575788550851711440766217713572120422532147076098033773319807483288289076502619814307291222460188968973473511069445101622663494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G028082P03AtanPositive.hi) = N3.frac (1696209157467) 1099511627776 := root129_rup_cert (1696209157467 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P03AtanValue.lo = N3.frac (1696209157465) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G028082P03AtanValue.hi = N3.frac (1696209157467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696209157465 : Int) * 1099511627776 = (1696209157465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P03AtanPositive.lo) = q11EdgeS000G028082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696209157467 : Int) * 1099511627776 = (1696209157467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P03AtanPositive.hi) = q11EdgeS000G028082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P03 : EV := ⟨⟨((-742855552073 : Rat) / 1099511627776), ((-742855552067 : Rat) / 1099511627776)⟩, ⟨((1269075302053 : Rat) / 2199023255552), ((634537651029 : Rat) / 1099511627776)⟩, ⟨((1696209157465 : Rat) / 1099511627776), ((1696209157467 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G028082P03AtU_exact : edge q11EdgeS000G028082P03U q11EdgeS000G028082Y = q11EdgeS000G028082P03 := by
  refine q11Edge082_exact q11EdgeS000G028082P03U q11EdgeS000G028082Y q11EdgeS000G028082P03LogArgument q11EdgeS000G028082P03AtanArgument q11EdgeS000G028082P03LogValue q11EdgeS000G028082P03AtanValue q11EdgeS000G028082P03
    q11EdgeS000G028082P03LogArgument_exact q11EdgeS000G028082P03AtanArgument_exact q11EdgeS000G028082P03LogValue_exact q11EdgeS000G028082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P03U = N3.frac (2226286839274570698111) (1250597472556023351250) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (1250597472556023351250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250597472556023351249 rfl
  have hInt18 : (0 : Int) * 1250597472556023351250 ≤ (2226286839274570698111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226286839274570698111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P03LogValue.lo = N3.frac (1269075302053) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G028082P03LogValue.hi = N3.frac (634537651029) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269075302053 : Int) * (2199023255552 : Int) = (1269075302053 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) = N3.frac (1269075302053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634537651029 : Int) * (1099511627776 : Int) = (634537651029 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) = N3.frac (634537651029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P03AtanValue.lo = N3.frac (1696209157465) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G028082P03AtanValue.hi = N3.frac (1696209157467) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269075302053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929947953499 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929947953499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750092925485249444572708208640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226286839274570698111 : Int) * (-929947953499 : Int) * (2750092925485249444572708208640000 : Int) = (-2070330890085144158460116195140389 : Int) * 1250597472556023351250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2070330890085144158460116195140389) (2750092925485249444572708208640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (1696209157465 : Int) * (8594040392141404514289713152 : Int) = (663451057166365331630078125 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.lo) = N3.frac (663451057166365331630078125) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750092925485249444572708208640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750092925485249444572708208640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2070330890085144158460116195140389 : Int) * 8594040392141404514289713152 + (663451057166365331630078125 : Int) * 2750092925485249444572708208640000) * (2750092925485249444572708208640000 : Int) = (-1858026551791907252338491195140389 : Int) * 2750092925485249444572708208640000 * 8594040392141404514289713152 := rfl
  have hBridge57 : ((q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.lo)) = N3.frac (-1858026551791907252338491195140389) (2750092925485249444572708208640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634537651029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464973976747 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) - (1 : Rat)) = N3.frac (-464973976747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250597472556023351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375046462742624722286354104320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226286839274570698111 : Int) * (-464973976747 : Int) * (1375046462742624722286354104320000 : Int) = (-1035165445037006362131871670824917 : Int) * 1250597472556023351250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1035165445037006362131871670824917) (1375046462742624722286354104320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (1696209157467 : Int) * (8594040392141404514289713152 : Int) = (663451057167147606686484375 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.hi) = N3.frac (663451057167147606686484375) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375046462742624722286354104320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375046462742624722286354104320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1035165445037006362131871670824917 : Int) * 8594040392141404514289713152 + (663451057167147606686484375 : Int) * 1375046462742624722286354104320000) * (1375046462742624722286354104320000 : Int) = (-929013275890262745062034170824917 : Int) * 1375046462742624722286354104320000 * 8594040392141404514289713152 := rfl
  have hBridge77 : ((q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.hi)) = N3.frac (-929013275890262745062034170824917) (1375046462742624722286354104320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750092925485249444572708208640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-742855552073 : Int) * 2750092925485249444572708208640000 ≤ (-1858026551791907252338491195140389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1648314923861733409353298278875136 rfl
  have hInt80 : (-1858026551791907252338491195140389 : Int) * 1099511627776 < ((-742855552073 : Int)+1) * 2750092925485249444572708208640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101778001623516035219409929764863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.lo))) = N3.frac (-742855552073) 1099511627776 := root129_rdn_cert (-742855552073 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375046462742624722286354104320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-742855552067 : Int)-1) * 1375046462742624722286354104320000 < (-929013275890262745062034170824917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206115097887464086132324363665407 rfl
  have hInt84 : (-929013275890262745062034170824917 : Int) * 1099511627776 ≤ (-742855552067 : Int) * 1375046462742624722286354104320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168931364855160636154029740654592 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.hi))) = N3.frac (-742855552067) 1099511627776 := root129_rup_cert (-742855552067 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P03.g.lo = N3.frac (-742855552073) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-742855552073 : Int) * 1099511627776 = (-742855552073 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.lo))) = q11EdgeS000G028082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P03.g.hi = N3.frac (-742855552067) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-742855552067 : Int) * 1099511627776 = (-742855552067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P03AtanValue.hi))) = q11EdgeS000G028082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P03.l.lo = N3.frac (1269075302053) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269075302053 : Int) * 2199023255552 = (1269075302053 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.lo) = q11EdgeS000G028082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P03.l.hi = N3.frac (634537651029) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634537651029 : Int) * 1099511627776 = (634537651029 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P03LogValue.hi) = q11EdgeS000G028082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P03.a.lo = N3.frac (1696209157465) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696209157465 : Int) * 1099511627776 = (1696209157465 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G028082P03AtanValue.lo = q11EdgeS000G028082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P03.a.hi = N3.frac (1696209157467) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696209157467 : Int) * 1099511627776 = (1696209157467 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G028082P03AtanValue.hi = q11EdgeS000G028082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P03_exact : edge (q11EdgeS000G028082X - pinnedEdge 3) q11EdgeS000G028082Y = q11EdgeS000G028082P03 := by
  rw [q11EdgeS000G028082P03U_exact]
  exact q11EdgeS000G028082P03AtU_exact

end Li2Lean.P0.Q11Data
end
