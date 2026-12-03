/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082F00U : Rat := ((14533606311061702901301 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082F00LogArgument : Rat := ((211346119149339023547536754669250960947492601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082F00AtanArgument : Rat := ((14533606311061702901301 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082F00U_exact : q11EdgeS000G039082X + frequencyEdge 0 = q11EdgeS000G039082F00U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 2 + (1 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (14533606311061702901301 : Int) * 5004592084224422245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G039082X + frequencyEdge 0) = N3.frac (14533606311061702901301) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082F00U = N3.frac (14533606311061702901301) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14533606311061702901301 : Int) * 5004592084224422245000 = (14533606311061702901301 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X + frequencyEdge 0) = q11EdgeS000G039082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082F00LogArgument_exact : q11EdgeS000G039082F00U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082F00LogArgument := by
  have hBridge1 : q11EdgeS000G039082F00U = N3.frac (14533606311061702901301) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14533606311061702901301 : Int) * (14533606311061702901301 : Int) * (25045941929481746637651382504050840025000000 : Int) = (211225712404932560072514254669250960947492601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082F00U * q11EdgeS000G039082F00U) = N3.frac (211225712404932560072514254669250960947492601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00U ^ 2) = (q11EdgeS000G039082F00U * q11EdgeS000G039082F00U) := pow_two q11EdgeS000G039082F00U
  have hBridge8 : (q11EdgeS000G039082F00U ^ 2) = N3.frac (211225712404932560072514254669250960947492601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211225712404932560072514254669250960947492601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (211346119149339023547536754669250960947492601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082F00U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (211346119149339023547536754669250960947492601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082F00LogArgument = N3.frac (211346119149339023547536754669250960947492601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211346119149339023547536754669250960947492601 : Int) * 25045941929481746637651382504050840025000000 = (211346119149339023547536754669250960947492601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082F00U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082F00AtanArgument_exact : q11EdgeS000G039082F00U / q11EdgeS000G039082Y = q11EdgeS000G039082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G039082F00U = N3.frac (14533606311061702901301) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14533606311061702901301 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (14533606311061702901301 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082F00U / q11EdgeS000G039082Y) = N3.frac (14533606311061702901301) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082F00AtanArgument = N3.frac (14533606311061702901301) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14533606311061702901301 : Int) * 346996749850000000000 = (14533606311061702901301 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082F00U / q11EdgeS000G039082Y) = q11EdgeS000G039082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082F00LogK : Int := 3
def q11EdgeS000G039082F00LogDown : Rat := ((1159756319727 : Rat) / 1099511627776)
def q11EdgeS000G039082F00LogUp : Rat := ((72484769983 : Rat) / 68719476736)
def q11EdgeS000G039082F00LogY : Rat := ((60244691951 : Rat) / 2259267947503)
theorem q11EdgeS000G039082F00LogK_exact : logRed q11EdgeS000G039082F00LogArgument = q11EdgeS000G039082F00LogK := by
  have hBridge1 : q11EdgeS000G039082F00LogArgument = N3.frac (211346119149339023547536754669250960947492601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-960987200112289878735445678934955943732599 : Int) * 211346119149339023547536754669250960947492601 + (8109134640165010814315615116152691323473995 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082F00LogArgument.num = (211346119149339023547536754669250960947492601 : Int) ∧ q11EdgeS000G039082F00LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (-960987200112289878735445678934955943732599) (8109134640165010814315615116152691323473995) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211346119149339023547536754669250960947492601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211346119149339023547536754669250960947492601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211346119149339023547536754669250960947492601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200367535435853973101211060032406720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211346119149339023547536754669250960947492601 : Int) * 1 * (200367535435853973101211060032406720200000000 : Int) = (211346119149339023547536754669250960947492601 : Int) * 25045941929481746637651382504050840025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082F00LogArgument / pow2z (3 : Int)) = N3.frac (211346119149339023547536754669250960947492601) (200367535435853973101211060032406720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200367535435853973101211060032406720200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200367535435853973101211060032406720199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211346119149339023547536754669250960947492601 : Int) * 3 ≤ (4 : Int) * 200367535435853973101211060032406720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167431784295398821762233976121873997957522197 rfl
  have hBridge42 : (q11EdgeS000G039082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200367535435853973101211060032406720200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200367535435853973101211060032406720199999999 rfl
  have hInt45 : (2 : Int) * 200367535435853973101211060032406720200000000 ≤ (211346119149339023547536754669250960947492601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233303286576309124440188143942939442442477803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G039082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211346119149339023547536754669250960947492601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G039082F00LogDown_exact : rdn (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK) = q11EdgeS000G039082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogArgument = N3.frac (211346119149339023547536754669250960947492601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200367535435853973101211060032406720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211346119149339023547536754669250960947492601 : Int) * 1 * (200367535435853973101211060032406720200000000 : Int) = (211346119149339023547536754669250960947492601 : Int) * 25045941929481746637651382504050840025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK) = N3.frac (211346119149339023547536754669250960947492601) (200367535435853973101211060032406720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200367535435853973101211060032406720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159756319727 : Int) * 200367535435853973101211060032406720200000000 ≤ (211346119149339023547536754669250960947492601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174931487979139371724013392455167605826085376 rfl
  have hInt18 : (211346119149339023547536754669250960947492601 : Int) * 1099511627776 < ((1159756319727 : Int)+1) * 200367535435853973101211060032406720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25436047456714601377197667577239114373914623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK)) = N3.frac (1159756319727) 1099511627776 := root129_rdn_cert (1159756319727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F00LogDown = N3.frac (1159756319727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159756319727 : Int) * 1099511627776 = (1159756319727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK)) = q11EdgeS000G039082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F00LogUp_exact : rup (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK) = q11EdgeS000G039082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G039082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G039082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogArgument = N3.frac (211346119149339023547536754669250960947492601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200367535435853973101211060032406720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211346119149339023547536754669250960947492601 : Int) * 1 * (200367535435853973101211060032406720200000000 : Int) = (211346119149339023547536754669250960947492601 : Int) * 25045941929481746637651382504050840025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK) = N3.frac (211346119149339023547536754669250960947492601) (200367535435853973101211060032406720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200367535435853973101211060032406720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159756319728 : Int)-1) * 200367535435853973101211060032406720200000000 < (211346119149339023547536754669250960947492601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174931487979139371724013392455167605826085375 rfl
  have hInt18 : (211346119149339023547536754669250960947492601 : Int) * 1099511627776 ≤ (1159756319728 : Int) * 200367535435853973101211060032406720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25436047456714601377197667577239114373914624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK)) = N3.frac (1159756319728) 1099511627776 := root129_rup_cert (1159756319728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082F00LogUp = N3.frac (72484769983) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159756319728 : Int) * 68719476736 = (72484769983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082F00LogArgument / pow2z q11EdgeS000G039082F00LogK)) = q11EdgeS000G039082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082F00LogY_exact : logCoordinate q11EdgeS000G039082F00LogDown = q11EdgeS000G039082F00LogY := by
  have hBridge1 : q11EdgeS000G039082F00LogDown = N3.frac (1159756319727) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159756319727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60244691951 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082F00LogDown - (1 : Rat)) = N3.frac (60244691951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159756319727 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259267947503 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082F00LogDown + (1 : Rat)) = N3.frac (2259267947503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60244691951 : Int) * 1099511627776 * (2259267947503 : Int) = (60244691951 : Int) * 1099511627776 * (2259267947503 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082F00LogDown - (1 : Rat)) / (q11EdgeS000G039082F00LogDown + (1 : Rat))) = N3.frac (60244691951) (2259267947503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082F00LogDown = ((q11EdgeS000G039082F00LogDown - (1 : Rat)) / (q11EdgeS000G039082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082F00LogDown = N3.frac (60244691951) (2259267947503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt23 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60244691951 : Int) * 2259267947503 = (60244691951 : Int) * 2259267947503 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082F00LogDown = q11EdgeS000G039082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082F00LogH0 : Rat := ((1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916 : Rat) / 1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255)
def q11EdgeS000G039082F00LogH1 : Rat := ((112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261 : Rat) / 336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695)
def q11EdgeS000G039082F00LogH2 : Rat := ((13172320299759438376749614162086494671373451713495048593304584218689370235296 : Rat) / 65828149200610485850424130771389023997097999250328181249790513438198046835855)
def q11EdgeS000G039082F00LogH3 : Rat := ((368678977701645131083120115547939998389851968473625 : Rat) / 2579325540283872272325357432253391299653262807178019)
def q11EdgeS000G039082F00LogH4 : Rat := ((56179873050933039960962708 : Rat) / 505324874202827418029565891)
def q11EdgeS000G039082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F00LogP1 : Rat := ((3629422908270884186401 : Rat) / 5104291658614418363935009)
def q11EdgeS000G039082F00LogP2 : Rat := ((13172710647081483007150841190658131713332801 : Rat) / 26053793336200730023488458911650417168214775830081)
def q11EdgeS000G039082F00LogP3 : Rat := ((47809337786541316775096448598389181317865543108106159963031439201 : Rat) / 132986160001233304748331577315937422216359594445107436868263663511511205729)
def q11EdgeS000G039082F00LogP4 : Rat := ((173520305791733862760697565254831401151306002000872494076490068489840748153546982505601 : Rat) / 678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561)
def q11EdgeS000G039082F00LogP5 : Rat := ((629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001 : Rat) / 3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049)
def q11EdgeS000G039082F00LogP6 : Rat := ((2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401 : Rat) / 17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441)
theorem q11EdgeS000G039082F00LogH6_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 6 0 = q11EdgeS000G039082F00LogH6 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082F00LogH5_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 5 1 = q11EdgeS000G039082F00LogH5 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3629422908270884186401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5104291658614418363935009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH6)) = q11EdgeS000G039082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 5 0 q11EdgeS000G039082F00LogH6 q11EdgeS000G039082F00LogH5 q11EdgeS000G039082F00LogH6_exact hBridge32
theorem q11EdgeS000G039082F00LogH4_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 4 2 = q11EdgeS000G039082F00LogH4 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH4 = N3.frac (56179873050933039960962708) (505324874202827418029565891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56147208244758602003285099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3629422908270884186401 : Int) * (1 : Int) * (56147208244758602003285099 : Int) = (3629422908270884186401 : Int) * 5104291658614418363935009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH5) = N3.frac (3629422908270884186401) (56147208244758602003285099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56147208244758602003285099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505324874202827418029565891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56147208244758602003285099 + (3629422908270884186401 : Int) * 9) * (505324874202827418029565891 : Int) = (56179873050933039960962708 : Int) * 9 * 56147208244758602003285099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH5)) = N3.frac (56179873050933039960962708) (505324874202827418029565891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505324874202827418029565891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505324874202827418029565891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56179873050933039960962708 : Int) * 505324874202827418029565891 = (56179873050933039960962708 : Int) * 505324874202827418029565891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH5)) = q11EdgeS000G039082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 4 1 q11EdgeS000G039082F00LogH5 q11EdgeS000G039082F00LogH4 q11EdgeS000G039082F00LogH5_exact hBridge32
theorem q11EdgeS000G039082F00LogH3_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 3 3 = q11EdgeS000G039082F00LogH3 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH3 = N3.frac (368678977701645131083120115547939998389851968473625) (2579325540283872272325357432253391299653262807178019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F00LogH4 = N3.frac (56179873050933039960962708) (505324874202827418029565891) := rfl
  have hInt19 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505324874202827418029565891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2579325540283872272325357432253391299653262807178019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3629422908270884186401 : Int) * (56179873050933039960962708 : Int) * (2579325540283872272325357432253391299653262807178019 : Int) = (203900518234806465211910940312669867957281733908 : Int) * 5104291658614418363935009 * 505324874202827418029565891 := rfl
  have hBridge23 : ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH4) = N3.frac (203900518234806465211910940312669867957281733908) (2579325540283872272325357432253391299653262807178019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2579325540283872272325357432253391299653262807178019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2579325540283872272325357432253391299653262807178019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2579325540283872272325357432253391299653262807178019 + (203900518234806465211910940312669867957281733908 : Int) * 7) * (2579325540283872272325357432253391299653262807178019 : Int) = (368678977701645131083120115547939998389851968473625 : Int) * 7 * 2579325540283872272325357432253391299653262807178019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH4)) = N3.frac (368678977701645131083120115547939998389851968473625) (2579325540283872272325357432253391299653262807178019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2579325540283872272325357432253391299653262807178019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2579325540283872272325357432253391299653262807178019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (368678977701645131083120115547939998389851968473625 : Int) * 2579325540283872272325357432253391299653262807178019 = (368678977701645131083120115547939998389851968473625 : Int) * 2579325540283872272325357432253391299653262807178019 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH4)) = q11EdgeS000G039082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 3 2 q11EdgeS000G039082F00LogH4 q11EdgeS000G039082F00LogH3 q11EdgeS000G039082F00LogH4_exact hBridge32
theorem q11EdgeS000G039082F00LogH2_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 2 4 = q11EdgeS000G039082F00LogH2 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH2 = N3.frac (13172320299759438376749614162086494671373451713495048593304584218689370235296) (65828149200610485850424130771389023997097999250328181249790513438198046835855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F00LogH3 = N3.frac (368678977701645131083120115547939998389851968473625) (2579325540283872272325357432253391299653262807178019) := rfl
  have hInt19 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2579325540283872272325357432253391299653262807178019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13165629840122097170084826154277804799419599850065636249958102687639609367171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3629422908270884186401 : Int) * (368678977701645131083120115547939998389851968473625 : Int) * (13165629840122097170084826154277804799419599850065636249958102687639609367171 : Int) = (1338091927468241332957601561737974390770372685882468669296306209952173625 : Int) * 5104291658614418363935009 * 2579325540283872272325357432253391299653262807178019 := rfl
  have hBridge23 : ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH3) = N3.frac (1338091927468241332957601561737974390770372685882468669296306209952173625) (13165629840122097170084826154277804799419599850065636249958102687639609367171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13165629840122097170084826154277804799419599850065636249958102687639609367171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65828149200610485850424130771389023997097999250328181249790513438198046835855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13165629840122097170084826154277804799419599850065636249958102687639609367171 + (1338091927468241332957601561737974390770372685882468669296306209952173625 : Int) * 5) * (65828149200610485850424130771389023997097999250328181249790513438198046835855 : Int) = (13172320299759438376749614162086494671373451713495048593304584218689370235296 : Int) * 5 * 13165629840122097170084826154277804799419599850065636249958102687639609367171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH3)) = N3.frac (13172320299759438376749614162086494671373451713495048593304584218689370235296) (65828149200610485850424130771389023997097999250328181249790513438198046835855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65828149200610485850424130771389023997097999250328181249790513438198046835855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65828149200610485850424130771389023997097999250328181249790513438198046835855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13172320299759438376749614162086494671373451713495048593304584218689370235296 : Int) * 65828149200610485850424130771389023997097999250328181249790513438198046835855 = (13172320299759438376749614162086494671373451713495048593304584218689370235296 : Int) * 65828149200610485850424130771389023997097999250328181249790513438198046835855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH3)) = q11EdgeS000G039082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 2 3 q11EdgeS000G039082F00LogH3 q11EdgeS000G039082F00LogH2 q11EdgeS000G039082F00LogH3_exact hBridge32
theorem q11EdgeS000G039082F00LogH1_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 1 5 = q11EdgeS000G039082F00LogH1 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH1 = N3.frac (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261) (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F00LogH2 = N3.frac (13172320299759438376749614162086494671373451713495048593304584218689370235296) (65828149200610485850424130771389023997097999250328181249790513438198046835855) := rfl
  have hInt19 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65828149200610485850424130771389023997097999250328181249790513438198046835855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3629422908270884186401 : Int) * (13172320299759438376749614162086494671373451713495048593304584218689370235296 : Int) * (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) = (47807921051028505801203096120744464184890204921635801441753998975065753900139906875503222893409696 : Int) * 5104291658614418363935009 * 65828149200610485850424130771389023997097999250328181249790513438198046835855 := rfl
  have hBridge23 : ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH2) = N3.frac (47807921051028505801203096120744464184890204921635801441753998975065753900139906875503222893409696) (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 + (47807921051028505801203096120744464184890204921635801441753998975065753900139906875503222893409696 : Int) * 3) * (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) = (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261 : Int) * 3 * 336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH2)) = N3.frac (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261) (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261 : Int) * 336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 = (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261 : Int) * 336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH2)) = q11EdgeS000G039082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 1 4 q11EdgeS000G039082F00LogH2 q11EdgeS000G039082F00LogH1 q11EdgeS000G039082F00LogH2_exact hBridge32
theorem q11EdgeS000G039082F00LogH0_exact : hsum (q11EdgeS000G039082F00LogY ^ 2) 0 6 = q11EdgeS000G039082F00LogH0 := by
  have hBridge1 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt2 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge6 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge8 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082F00LogH0 = N3.frac (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916) (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082F00LogH1 = N3.frac (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261) (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695) := rfl
  have hInt19 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3629422908270884186401 : Int) * (112049832209951526894586433673143400234159263948531882036135821834790023353220305101411995349330392261 : Int) * (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) = (406676227890706864915351386737816957355791796631853090733260105170361461507681337418522831257558166289204674075763171842661 : Int) * 5104291658614418363935009 * 336006072866701495166355691731067967309923121230830738704082203507444872797960495583609476379310947695 := rfl
  have hBridge23 : ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH1) = N3.frac (406676227890706864915351386737816957355791796631853090733260105170361461507681337418522831257558166289204674075763171842661) (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 + (406676227890706864915351386737816957355791796631853090733260105170361461507681337418522831257558166289204674075763171842661 : Int) * 1) * (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) = (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916 : Int) * 1 * 1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH1)) = N3.frac (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916) (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916 : Int) * 1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 = (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916 : Int) * 1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082F00LogY ^ 2) * q11EdgeS000G039082F00LogH1)) = q11EdgeS000G039082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 0 5 q11EdgeS000G039082F00LogH1 q11EdgeS000G039082F00LogH0 q11EdgeS000G039082F00LogH1_exact hBridge32
theorem q11EdgeS000G039082F00LogP0_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F00LogP0 := by
  have hBridge1 : q11EdgeS000G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082F00LogP1_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F00LogP1 := by
  have hBridge1 : q11EdgeS000G039082F00LogP1 = N3.frac (3629422908270884186401) (5104291658614418363935009) := rfl
  have hBridge2 : q11EdgeS000G039082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt4 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge8 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge10 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3629422908270884186401 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 1 * 5104291658614418363935009 := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogP0 * (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3629422908270884186401 : Int) * 5104291658614418363935009 = (3629422908270884186401 : Int) * 5104291658614418363935009 := rfl
  have hBridge19 : (q11EdgeS000G039082F00LogP0 * (q11EdgeS000G039082F00LogY ^ 2)) = q11EdgeS000G039082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 0 q11EdgeS000G039082F00LogP0 q11EdgeS000G039082F00LogP1 q11EdgeS000G039082F00LogP0_exact hBridge19
theorem q11EdgeS000G039082F00LogP2_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F00LogP2 := by
  have hBridge1 : q11EdgeS000G039082F00LogP2 = N3.frac (13172710647081483007150841190658131713332801) (26053793336200730023488458911650417168214775830081) := rfl
  have hBridge2 : q11EdgeS000G039082F00LogP1 = N3.frac (3629422908270884186401) (5104291658614418363935009) := rfl
  have hBridge3 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt4 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge8 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge10 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge9.trans hBridge8
  have hInt11 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26053793336200730023488458911650417168214775830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3629422908270884186401 : Int) * (3629422908270884186401 : Int) * (26053793336200730023488458911650417168214775830081 : Int) = (13172710647081483007150841190658131713332801 : Int) * 5104291658614418363935009 * 5104291658614418363935009 := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogP1 * (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (13172710647081483007150841190658131713332801) (26053793336200730023488458911650417168214775830081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26053793336200730023488458911650417168214775830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26053793336200730023488458911650417168214775830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13172710647081483007150841190658131713332801 : Int) * 26053793336200730023488458911650417168214775830081 = (13172710647081483007150841190658131713332801 : Int) * 26053793336200730023488458911650417168214775830081 := rfl
  have hBridge19 : (q11EdgeS000G039082F00LogP1 * (q11EdgeS000G039082F00LogY ^ 2)) = q11EdgeS000G039082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 1 q11EdgeS000G039082F00LogP1 q11EdgeS000G039082F00LogP2 q11EdgeS000G039082F00LogP1_exact hBridge19
theorem q11EdgeS000G039082F00LogP3_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F00LogP3 := by
  have hBridge1 : q11EdgeS000G039082F00LogP3 = N3.frac (47809337786541316775096448598389181317865543108106159963031439201) (132986160001233304748331577315937422216359594445107436868263663511511205729) := rfl
  have hBridge2 : q11EdgeS000G039082F00LogP2 = N3.frac (13172710647081483007150841190658131713332801) (26053793336200730023488458911650417168214775830081) := rfl
  have hBridge3 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt4 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge8 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge10 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge9.trans hBridge8
  have hInt11 : (26053793336200730023488458911650417168214775830081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132986160001233304748331577315937422216359594445107436868263663511511205729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13172710647081483007150841190658131713332801 : Int) * (3629422908270884186401 : Int) * (132986160001233304748331577315937422216359594445107436868263663511511205729 : Int) = (47809337786541316775096448598389181317865543108106159963031439201 : Int) * 26053793336200730023488458911650417168214775830081 * 5104291658614418363935009 := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogP2 * (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (47809337786541316775096448598389181317865543108106159963031439201) (132986160001233304748331577315937422216359594445107436868263663511511205729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132986160001233304748331577315937422216359594445107436868263663511511205729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132986160001233304748331577315937422216359594445107436868263663511511205729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47809337786541316775096448598389181317865543108106159963031439201 : Int) * 132986160001233304748331577315937422216359594445107436868263663511511205729 = (47809337786541316775096448598389181317865543108106159963031439201 : Int) * 132986160001233304748331577315937422216359594445107436868263663511511205729 := rfl
  have hBridge19 : (q11EdgeS000G039082F00LogP2 * (q11EdgeS000G039082F00LogY ^ 2)) = q11EdgeS000G039082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 2 q11EdgeS000G039082F00LogP2 q11EdgeS000G039082F00LogP3 q11EdgeS000G039082F00LogP2_exact hBridge19
theorem q11EdgeS000G039082F00LogP4_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F00LogP4 := by
  have hBridge1 : q11EdgeS000G039082F00LogP4 = N3.frac (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601) (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561) := rfl
  have hBridge2 : q11EdgeS000G039082F00LogP3 = N3.frac (47809337786541316775096448598389181317865543108106159963031439201) (132986160001233304748331577315937422216359594445107436868263663511511205729) := rfl
  have hBridge3 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt4 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge8 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge10 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge9.trans hBridge8
  have hInt11 : (132986160001233304748331577315937422216359594445107436868263663511511205729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47809337786541316775096448598389181317865543108106159963031439201 : Int) * (3629422908270884186401 : Int) * (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 : Int) = (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601 : Int) * 132986160001233304748331577315937422216359594445107436868263663511511205729 * 5104291658614418363935009 := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogP3 * (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601) (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601 : Int) * 678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 = (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601 : Int) * 678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 := rfl
  have hBridge19 : (q11EdgeS000G039082F00LogP3 * (q11EdgeS000G039082F00LogY ^ 2)) = q11EdgeS000G039082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 3 q11EdgeS000G039082F00LogP3 q11EdgeS000G039082F00LogP4 q11EdgeS000G039082F00LogP3_exact hBridge19
theorem q11EdgeS000G039082F00LogP5_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F00LogP5 := by
  have hBridge1 : q11EdgeS000G039082F00LogP5 = N3.frac (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001) (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049) := rfl
  have hBridge2 : q11EdgeS000G039082F00LogP4 = N3.frac (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601) (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561) := rfl
  have hBridge3 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt4 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge8 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge10 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge9.trans hBridge8
  have hInt11 : (678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173520305791733862760697565254831401151306002000872494076490068489840748153546982505601 : Int) * (3629422908270884186401 : Int) * (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 : Int) = (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001 : Int) * 678800147205457565992637761072864580424087113597637855967842835368575500601940395118402982584466561 * 5104291658614418363935009 := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogP4 * (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001) (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001 : Int) * 3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 = (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001 : Int) * 3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 := rfl
  have hBridge19 : (q11EdgeS000G039082F00LogP4 * (q11EdgeS000G039082F00LogY ^ 2)) = q11EdgeS000G039082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 4 q11EdgeS000G039082F00LogP4 q11EdgeS000G039082F00LogP5 q11EdgeS000G039082F00LogP4_exact hBridge19
theorem q11EdgeS000G039082F00LogP6_exact : (q11EdgeS000G039082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F00LogP6 := by
  have hBridge1 : q11EdgeS000G039082F00LogP6 = N3.frac (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401) (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441) := rfl
  have hBridge2 : q11EdgeS000G039082F00LogP5 = N3.frac (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001) (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049) := rfl
  have hBridge3 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hInt4 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge8 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge10 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge9.trans hBridge8
  have hInt11 : (3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (629778572890687865401450420960762496739564188115158847038901782461566680684969397557734225086066307310532001 : Int) * (3629422908270884186401 : Int) * (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 : Int) = (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401 : Int) * 3464793929247056342054025922461608444553922775769548765305466660955292832684733759792974408722753986325376445981179137734049 * 5104291658614418363935009 := rfl
  have hBridge15 : (q11EdgeS000G039082F00LogP5 * (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401) (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401 : Int) * 17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 = (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401 : Int) * 17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 := rfl
  have hBridge19 : (q11EdgeS000G039082F00LogP5 * (q11EdgeS000G039082F00LogY ^ 2)) = q11EdgeS000G039082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00LogY ^ 2) 5 q11EdgeS000G039082F00LogP5 q11EdgeS000G039082F00LogP6 q11EdgeS000G039082F00LogP5_exact hBridge19
def q11EdgeS000G039082F00LogPositive : QI := ⟨((1172511145421 : Rat) / 549755813888), ((586255572711 : Rat) / 274877906944)⟩
theorem q11EdgeS000G039082F00LogPositive_exact : logPos q11EdgeS000G039082F00LogArgument q11EdgeS000G039082F00LogK = q11EdgeS000G039082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082F00LogArgument q11EdgeS000G039082F00LogK q11EdgeS000G039082F00LogDown q11EdgeS000G039082F00LogUp q11EdgeS000G039082F00LogY q11EdgeS000G039082F00LogH0 q11EdgeS000G039082F00LogP6 q11EdgeS000G039082F00LogPositive
    q11EdgeS000G039082F00LogDown_exact q11EdgeS000G039082F00LogUp_exact q11EdgeS000G039082F00LogY_exact q11EdgeS000G039082F00LogH0_exact q11EdgeS000G039082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00LogDown = N3.frac (1159756319727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082F00LogUp = N3.frac (72484769983) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G039082F00LogY = N3.frac (60244691951) (2259267947503) := rfl
  have hBridge7 : q11EdgeS000G039082F00LogH0 = N3.frac (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916) (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255) := rfl
  have hBridge8 : q11EdgeS000G039082F00LogP6 = N3.frac (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401) (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159756319727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159756319726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259267947503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259267947502 rfl
  have hInt15 : (0 : Int) * 2259267947503 ≤ (60244691951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60244691951 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G039082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60244691951 : Int) * (1715479671205183596181658183005233997011547565802558491916939257278040313640450892434940855149020781397350545434759436350196916 : Int) * (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) = (103348544339959050666362377071528705570633137691559038433195129033494273452228387387486048127357269174580694937278911610708004962610223116 : Int) * 2259267947503 * 1715072994977292889316742831618496180054191774005926638826205997172869952178943211097522332317763223231061340760683673178354255 := rfl
  have hBridge21 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0) = N3.frac (103348544339959050666362377071528705570633137691559038433195129033494273452228387387486048127357269174580694937278911610708004962610223116) (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (103348544339959050666362377071528705570633137691559038433195129033494273452228387387486048127357269174580694937278911610708004962610223116 : Int) * (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) = (206697088679918101332724754143057411141266275383118076866390258066988546904456774774972096254714538349161389874557823221416009925220446232 : Int) * 1 * 3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) = N3.frac (206697088679918101332724754143057411141266275383118076866390258066988546904456774774972096254714538349161389874557823221416009925220446232) (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39955873797481842320357047010970453209109537010270225629598075296088577667755277443981566787366261195339433126398852137727327414637991564945650862278644149611823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60244691951 : Int) * (2285732779587607374895921631389750069341144679955469121786749014403052857786199244124157945750007279347243989953830807549359518401 : Int) * (39955873797481842320357047010970453209109537010270225629598075296088577667755277443981566787366261195339433126398852137727327414637991564945650862278644149611823 : Int) = (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * 2259267947503 * 17685318751873624925182286788581506376964962670121415840423554297588381559094602389699189489429590390305461700986635961038157253259964240335362421441 := rfl
  have hBridge31 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) = N3.frac (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351) (39955873797481842320357047010970453209109537010270225629598075296088577667755277443981566787366261195339433126398852137727327414637991564945650862278644149611823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259267947503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60244691951 : Int) * (60244691951 : Int) * (5104291658614418363935009 : Int) = (3629422908270884186401 : Int) * 2259267947503 * 2259267947503 := rfl
  have hBridge36 : (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) = N3.frac (3629422908270884186401) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G039082F00LogY ^ 2) = (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogY) := pow_two q11EdgeS000G039082F00LogY
  have hBridge38 : (q11EdgeS000G039082F00LogY ^ 2) = N3.frac (3629422908270884186401) (5104291658614418363935009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5104291658614418363935009 - (3629422908270884186401 : Int) * 1) * (5104291658614418363935009 : Int) = (5100662235706147479748608 : Int) * 1 * 5104291658614418363935009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2)) = N3.frac (5100662235706147479748608) (5104291658614418363935009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39955873797481842320357047010970453209109537010270225629598075296088577667755277443981566787366261195339433126398852137727327414637991564945650862278644149611823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5104291658614418363935009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39927463045632304321655256727003957579679045660995767254684409540403559500129851718808933098392556612901150446672473521562585061531212213003962119209701527781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5100662235706147479748608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * 5104291658614418363935009 * (39927463045632304321655256727003957579679045660995767254684409540403559500129851718808933098392556612901150446672473521562585061531212213003962119209701527781376 : Int) = (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * 39955873797481842320357047010970453209109537010270225629598075296088577667755277443981566787366261195339433126398852137727327414637991564945650862278644149611823 * (5100662235706147479748608 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))) = N3.frac (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351) (39927463045632304321655256727003957579679045660995767254684409540403559500129851718808933098392556612901150446672473521562585061531212213003962119209701527781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39927463045632304321655256727003957579679045660995767254684409540403559500129851718808933098392556612901150446672473521562585061531212213003962119209701527781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * (19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 : Int) = (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * 1 * 39927463045632304321655256727003957579679045660995767254684409540403559500129851718808933098392556612901150446672473521562585061531212213003962119209701527781376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2)))) = N3.frac (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351) (19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G039082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G039082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G039082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G039082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72484769983 : Int) * 1099511627776 - (1159756319727 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G039082F00LogUp - q11EdgeS000G039082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159756319727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159756319727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159756319727 : Int) = (1 : Int) * 1099511627776 * (1159756319727 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G039082F00LogUp - q11EdgeS000G039082F00LogDown) / q11EdgeS000G039082F00LogDown) = N3.frac (1) (1159756319727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((206697088679918101332724754143057411141266275383118076866390258066988546904456774774972096254714538349161389874557823221416009925220446232 : Int) * 19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 - (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * 3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265) * (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 : Int) = (58571779692225716137061377107530343141114732568297689477249934102712456377817168499914901571249417463934767588313254331085962919914001796357153299155416414522087 : Int) * 3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 * 19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) = N3.frac (58571779692225716137061377107530343141114732568297689477249934102712456377817168499914901571249417463934767588313254331085962919914001796357153299155416414522087) (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G039082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((58571779692225716137061377107530343141114732568297689477249934102712456377817168499914901571249417463934767588313254331085962919914001796357153299155416414522087 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840) * (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 : Int) = (223332355093385640091550420220106111874789593592115054251815492243873891290629672365644248176399794233290476109020509259749745673398730652973419785330932190102967250167733858359 : Int) * 1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogK : Rat) * L2.lo)) = N3.frac (223332355093385640091550420220106111874789593592115054251815492243873891290629672365644248176399794233290476109020509259749745673398730652973419785330932190102967250167733858359) (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (122000581528320929871724395554734314826797083964153733278202362484566431805952324696360628911755034094975737475943669093663454354678703984178773142029643557109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((206697088679918101332724754143057411141266275383118076866390258066988546904456774774972096254714538349161389874557823221416009925220446232 : Int) * 19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 + (137703267188558387117740569369312864946338150773639721639735197086464781571299785281368942238978158200282318535604675713184729413417961090351 : Int) * 3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265) * (122000581528320929871724395554734314826797083964153733278202362484566431805952324696360628911755034094975737475943669093663454354678703984178773142029643557109760 : Int) = (6507975521358412905800970722030196191562910577658011624594125631979202862020893353269558616010265982765039026066761303679668662092279569423052614959043570495633 : Int) * 3874809445180171534137914133244008196242479776569916305458474012361419317535262791111895331704258402137177563256681075020703270141276675265 * 19963731522816152160827628363501978789839522830497883627342204770201779750064925859404466549196278306450575223336236760781292530765606106501981059604850763890688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) = N3.frac (6507975521358412905800970722030196191562910577658011624594125631979202862020893353269558616010265982765039026066761303679668662092279569423052614959043570495633) (122000581528320929871724395554734314826797083964153733278202362484566431805952324696360628911755034094975737475943669093663454354678703984178773142029643557109760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (122000581528320929871724395554734314826797083964153733278202362484566431805952324696360628911755034094975737475943669093663454354678703984178773142029643557109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159756319727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6507975521358412905800970722030196191562910577658011624594125631979202862020893353269558616010265982765039026066761303679668662092279569423052614959043570495633 : Int) * 1159756319727 + (1 : Int) * 122000581528320929871724395554734314826797083964153733278202362484566431805952324696360628911755034094975737475943669093663454354678703984178773142029643557109760) * (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 : Int) = (58571779693172471272295818685182627306626292000533050084888275012898765934922373090413780391144697200689503371481912377522062095831251019352656062344148024718617 : Int) * 122000581528320929871724395554734314826797083964153733278202362484566431805952324696360628911755034094975737475943669093663454354678703984178773142029643557109760 * 1159756319727 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogUp - q11EdgeS000G039082F00LogDown) / q11EdgeS000G039082F00LogDown)) = N3.frac (58571779693172471272295818685182627306626292000533050084888275012898765934922373090413780391144697200689503371481912377522062095831251019352656062344148024718617) (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G039082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((58571779693172471272295818685182627306626292000533050084888275012898765934922373090413780391144697200689503371481912377522062095831251019352656062344148024718617 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840) * (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 : Int) = (223332355093475929697504443321809464733528313352267221296260707676729350537800756614910126136476697815248910477515119470836061218267936918282221057796166624018044161601411567561 : Int) * 1098005233754888368845519559992608833441173755677383599503821262361097886253570922267245660205795306854781637283493021842971089192108335857608958278266792013987840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogUp - q11EdgeS000G039082F00LogDown) / q11EdgeS000G039082F00LogDown)) + ((q11EdgeS000G039082F00LogK : Rat) * L2.hi)) = N3.frac (223332355093475929697504443321809464733528313352267221296260707676729350537800756614910126136476697815248910477515119470836061218267936918282221057796166624018044161601411567561) (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345022290842 : Int) * 104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 ≤ (223332355093385640091550420220106111874789593592115054251815492243873891290629672365644248176399794233290476109020509259749745673398730652973419785330932190102967250167733858359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16588339922129941196196828797031841000668713534956975559795386139207765666623767574695211281084245263409682811188673368558251116439193811685001804886559751543663637453114179584 rfl
  have hInt114 : (223332355093385640091550420220106111874789593592115054251815492243873891290629672365644248176399794233290476109020509259749745673398730652973419785330932190102967250167733858359 : Int) * 1099511627776 < ((2345022290842 : Int)+1) * 104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88125599149037849106606168791374610552787951091868700357240790767482630284987839239426574856095635532525150456356361215770504185237397666434749007478666232456336362546885820415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogK : Rat) * L2.lo))) = N3.frac (2345022290842) 1099511627776 := root129_rdn_cert (2345022290842 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345022290844 : Int)-1) * 104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 < (223332355093475929697504443321809464733528313352267221296260707676729350537800756614910126136476697815248910477515119470836061218267936918282221057796166624018044161601411567561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11148872464723712863155731197338139210417537399953059076661637817627735784172569658492024684827562943446333417789404761742841601540408721115251795933449206221227548310908174335 rfl
  have hInt118 : (223332355093475929697504443321809464733528313352267221296260707676729350537800756614910126136476697815248910477515119470836061218267936918282221057796166624018044161601411567561 : Int) * 1099511627776 ≤ (2345022290844 : Int) * 104713939071167790302802997588406451553456664626825675917036176906690395951611606814121786137179880795934833267545034584328755301676591478119750812365225984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93565066606444077439647266391068312343039127226872616840374539089062660167439037155629761452352317852488499849755629822585913700136182757004499016431776777778772451689091825664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogUp - q11EdgeS000G039082F00LogDown) / q11EdgeS000G039082F00LogDown)) + ((q11EdgeS000G039082F00LogK : Rat) * L2.hi))) = N3.frac (2345022290844) 1099511627776 := root129_rup_cert (2345022290844 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G039082F00LogPositive.lo = N3.frac (1172511145421) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G039082F00LogPositive.hi = N3.frac (586255572711) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345022290842 : Int) * 549755813888 = (1172511145421 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogK : Rat) * L2.lo))) = q11EdgeS000G039082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345022290844 : Int) * 274877906944 = (586255572711 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082F00LogY * q11EdgeS000G039082F00LogP6) / ((1 : Rat) - (q11EdgeS000G039082F00LogY ^ 2))))) + ((q11EdgeS000G039082F00LogUp - q11EdgeS000G039082F00LogDown) / q11EdgeS000G039082F00LogDown)) + ((q11EdgeS000G039082F00LogK : Rat) * L2.hi))) = q11EdgeS000G039082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G039082F00LogValue : QI := ⟨((1172511145421 : Rat) / 549755813888), ((586255572711 : Rat) / 274877906944)⟩
theorem q11EdgeS000G039082F00LogValue_exact : logI q11EdgeS000G039082F00LogArgument = q11EdgeS000G039082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082F00LogArgument q11EdgeS000G039082F00LogK q11EdgeS000G039082F00LogPositive q11EdgeS000G039082F00LogValue q11EdgeS000G039082F00LogK_exact q11EdgeS000G039082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00LogArgument = N3.frac (211346119149339023547536754669250960947492601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (211346119149339023547536754669250960947492601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211346119149339023547536754669250960947492600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F00LogPositive.lo = N3.frac (1172511145421) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G039082F00LogPositive.hi = N3.frac (586255572711) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G039082F00LogValue.lo = N3.frac (1172511145421) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G039082F00LogValue.hi = N3.frac (586255572711) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172511145421 : Int) * 549755813888 = (1172511145421 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G039082F00LogPositive.lo = q11EdgeS000G039082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (586255572711 : Int) * 274877906944 = (586255572711 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G039082F00LogPositive.hi = q11EdgeS000G039082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082F00AtanMagnitude : Rat := ((14533606311061702901301 : Rat) / 346996749850000000000)
def q11EdgeS000G039082F00AtanReduced : Rat := ((346996749850000000000 : Rat) / 14533606311061702901301)
def q11EdgeS000G039082F00AtanRatio : Rat := ((346996749850000000000 : Rat) / 14533606311061702901301)
def q11EdgeS000G039082F00AtanDown : Rat := ((3281420257 : Rat) / 137438953472)
def q11EdgeS000G039082F00AtanUp : Rat := ((26251362057 : Rat) / 1099511627776)
def q11EdgeS000G039082F00AtanIndex : Nat := 0
theorem q11EdgeS000G039082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082F00AtanArgument = q11EdgeS000G039082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082F00AtanArgument = N3.frac (14533606311061702901301) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (14533606311061702901301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14533606311061702901301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082F00AtanMagnitude = N3.frac (14533606311061702901301) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14533606311061702901301 : Int) * 346996749850000000000 = (14533606311061702901301 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082F00AtanArgument = q11EdgeS000G039082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082F00AtanMagnitude = q11EdgeS000G039082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G039082F00AtanMagnitude = N3.frac (14533606311061702901301) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (14533606311061702901301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14186609561211702901300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (14533606311061702901301 : Int) = (346996749850000000000 : Int) * 1 * (14533606311061702901301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082F00AtanMagnitude) = N3.frac (346996749850000000000) (14533606311061702901301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082F00AtanReduced = N3.frac (346996749850000000000) (14533606311061702901301) := rfl
  have hInt14 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 14533606311061702901301 = (346996749850000000000 : Int) * 14533606311061702901301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082F00AtanMagnitude) = q11EdgeS000G039082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082F00AtanIndex_exact : atIdx q11EdgeS000G039082F00AtanReduced = q11EdgeS000G039082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G039082F00AtanReduced = N3.frac (346996749850000000000) (14533606311061702901301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14533606311061702901301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14533606311061702901300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 14533606311061702901301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11757632312261702901300 rfl
  have hBridge13 : q11EdgeS000G039082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082F00AtanIndex]
theorem q11EdgeS000G039082F00AtanRatio_exact : (q11EdgeS000G039082F00AtanReduced - (q11EdgeS000G039082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082F00AtanReduced * ((q11EdgeS000G039082F00AtanIndex : Rat) / 4)) = q11EdgeS000G039082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G039082F00AtanReduced = N3.frac (346996749850000000000) (14533606311061702901301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 14533606311061702901301) * (14533606311061702901301 : Int) = (346996749850000000000 : Int) * 14533606311061702901301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082F00AtanReduced - ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (14533606311061702901301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14533606311061702901301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082F00AtanReduced * ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082F00AtanReduced * ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (14533606311061702901301 : Int) = (346996749850000000000 : Int) * 14533606311061702901301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F00AtanReduced - ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F00AtanReduced * ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (14533606311061702901301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082F00AtanRatio = N3.frac (346996749850000000000) (14533606311061702901301) := rfl
  have hInt35 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14533606311061702901301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 14533606311061702901301 = (346996749850000000000 : Int) * 14533606311061702901301 := rfl
  have hBridge38 : ((q11EdgeS000G039082F00AtanReduced - ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082F00AtanReduced * ((q11EdgeS000G039082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082F00AtanDown_exact : rdn q11EdgeS000G039082F00AtanRatio = q11EdgeS000G039082F00AtanDown := by
  have hBridge1 : q11EdgeS000G039082F00AtanRatio = N3.frac (346996749850000000000) (14533606311061702901301) := rfl
  have hInt2 : 0 < (14533606311061702901301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26251362056 : Int) * 14533606311061702901301 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9507663215641815565144 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((26251362056 : Int)+1) * 14533606311061702901301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5025943095419887336156 rfl
  have hBridge5 : (rdn q11EdgeS000G039082F00AtanRatio) = N3.frac (26251362056) 1099511627776 := root129_rdn_cert (26251362056 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26251362056 : Int) * 137438953472 = (3281420257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082F00AtanRatio) = q11EdgeS000G039082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082F00AtanUp_exact : rup q11EdgeS000G039082F00AtanRatio = q11EdgeS000G039082F00AtanUp := by
  have hBridge1 : q11EdgeS000G039082F00AtanRatio = N3.frac (346996749850000000000) (14533606311061702901301) := rfl
  have hInt2 : 0 < (14533606311061702901301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26251362057 : Int)-1) * 14533606311061702901301 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9507663215641815565143 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (26251362057 : Int) * 14533606311061702901301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5025943095419887336157 rfl
  have hBridge5 : (rup q11EdgeS000G039082F00AtanRatio) = N3.frac (26251362057) 1099511627776 := root129_rup_cert (26251362057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082F00AtanUp = N3.frac (26251362057) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26251362057 : Int) * 1099511627776 = (26251362057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082F00AtanRatio) = q11EdgeS000G039082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082F00AtanH0 : Rat := ((8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G039082F00AtanH1 : Rat := ((146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G039082F00AtanH2 : Rat := ((4668909787892647854528239045331081541624825600766969543868833638913797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G039082F00AtanH3 : Rat := ((35308726171557865397293933004746629325774506175 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G039082F00AtanH4 : Rat := ((207687215776136939888183 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G039082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082F00AtanP1 : Rat := ((10767718903049946049 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G039082F00AtanP2 : Rat := ((115943770375099133440897423101810710401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G039082F00AtanP3 : Rat := ((1248449927958837272886870065716052681210923179833413155649 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G039082F00AtanP4 : Rat := ((13442957888793715450440798743530226669777577640875453375565813998356289580801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G039082F00AtanP5 : Rat := ((144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G039082F00AtanP6 : Rat := ((1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G039082F00AtanH6_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 6 0 = q11EdgeS000G039082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082F00AtanH5_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 5 1 = q11EdgeS000G039082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10767718903049946049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH6)) = q11EdgeS000G039082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F00AtanDown ^ 2) 5 0 q11EdgeS000G039082F00AtanH6 q11EdgeS000G039082F00AtanH5 q11EdgeS000G039082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef773617af136cba : q11EdgeS000G039082F00AtanH4 = N3.frac (207687215776136939888183) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanH4_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 4 2 = q11EdgeS000G039082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH4 = N3.frac (207687215776136939888183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef773617af136cba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10767718903049946049 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-10767718903049946049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH5) = N3.frac (-10767718903049946049) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-10767718903049946049 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207687215776136939888183 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH5)) = N3.frac (207687215776136939888183) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207687215776136939888183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207687215776136939888183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH5)) = q11EdgeS000G039082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F00AtanDown ^ 2) 4 1 q11EdgeS000G039082F00AtanH5 q11EdgeS000G039082F00AtanH4 q11EdgeS000G039082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78d654e9a827c912 : q11EdgeS000G039082F00AtanH3 = N3.frac (35308726171557865397293933004746629325774506175) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanH3_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 3 3 = q11EdgeS000G039082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH3 = N3.frac (35308726171557865397293933004746629325774506175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78d654e9a827c912
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F00AtanH4 = N3.frac (207687215776136939888183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ef773617af136cba
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10767718903049946049 : Int) * (207687215776136939888183 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2236317559234522699806391304053614242638967 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH4) = N3.frac (-2236317559234522699806391304053614242638967) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2236317559234522699806391304053614242638967 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35308726171557865397293933004746629325774506175 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH4)) = N3.frac (35308726171557865397293933004746629325774506175) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35308726171557865397293933004746629325774506175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35308726171557865397293933004746629325774506175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH4)) = q11EdgeS000G039082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F00AtanDown ^ 2) 3 2 q11EdgeS000G039082F00AtanH4 q11EdgeS000G039082F00AtanH3 q11EdgeS000G039082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_627e8a01ed93a66b : q11EdgeS000G039082F00AtanH2 = N3.frac (4668909787892647854528239045331081541624825600766969543868833638913797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanH2_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 2 4 = q11EdgeS000G039082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH2 = N3.frac (4668909787892647854528239045331081541624825600766969543868833638913797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_627e8a01ed93a66b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F00AtanH3 = N3.frac (35308726171557865397293933004746629325774506175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78d654e9a827c912
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10767718903049946049 : Int) * (35308726171557865397293933004746629325774506175 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-380194438240097979564263699013894516561934087636927696473367352575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH3) = N3.frac (-380194438240097979564263699013894516561934087636927696473367352575) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-380194438240097979564263699013894516561934087636927696473367352575 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668909787892647854528239045331081541624825600766969543868833638913797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH3)) = N3.frac (4668909787892647854528239045331081541624825600766969543868833638913797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668909787892647854528239045331081541624825600766969543868833638913797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668909787892647854528239045331081541624825600766969543868833638913797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH3)) = q11EdgeS000G039082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F00AtanDown ^ 2) 2 3 q11EdgeS000G039082F00AtanH3 q11EdgeS000G039082F00AtanH2 q11EdgeS000G039082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2356d7ea5d58c5bb : q11EdgeS000G039082F00AtanH1 = N3.frac (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanH1_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 1 5 = q11EdgeS000G039082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH1 = N3.frac (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2356d7ea5d58c5bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F00AtanH2 = N3.frac (4668909787892647854528239045331081541624825600766969543868833638913797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_627e8a01ed93a66b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10767718903049946049 : Int) * (4668909787892647854528239045331081541624825600766969543868833638913797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-50273508179726578434968779512196172908429835375357818334614089224713948758906727811738053 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH2) = N3.frac (-50273508179726578434968779512196172908429835375357818334614089224713948758906727811738053) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-50273508179726578434968779512196172908429835375357818334614089224713948758906727811738053 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH2)) = N3.frac (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH2)) = q11EdgeS000G039082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F00AtanDown ^ 2) 1 4 q11EdgeS000G039082F00AtanH2 q11EdgeS000G039082F00AtanH1 q11EdgeS000G039082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_868c64f1da9baf55 : q11EdgeS000G039082F00AtanH0 = N3.frac (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanH0_exact : hsum (-q11EdgeS000G039082F00AtanDown ^ 2) 0 6 = q11EdgeS000G039082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge8 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (-10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082F00AtanH0 = N3.frac (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_868c64f1da9baf55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082F00AtanH1 = N3.frac (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2356d7ea5d58c5bb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10767718903049946049 : Int) * (146998261033465987774068454352539789827994444832384415274461774598544686127906961749802260027 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-1582835954045522014510896072013032344940989117817855047026750052287809469352391536080677813183845939800619283323 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH1) = N3.frac (-1582835954045522014510896072013032344940989117817855047026750052287809469352391536080677813183845939800619283323) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-1582835954045522014510896072013032344940989117817855047026750052287809469352391536080677813183845939800619283323 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH1)) = N3.frac (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082F00AtanDown ^ 2)) * q11EdgeS000G039082F00AtanH1)) = q11EdgeS000G039082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082F00AtanDown ^ 2) 0 5 q11EdgeS000G039082F00AtanH1 q11EdgeS000G039082F00AtanH0 q11EdgeS000G039082F00AtanH1_exact hBridge33
theorem q11EdgeS000G039082F00AtanP0_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd806f1fdc18c2b5 : q11EdgeS000G039082F00AtanP1 = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanP1_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP1 = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cd806f1fdc18c2b5
  have hBridge2 : q11EdgeS000G039082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge10 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10767718903049946049 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00AtanP0 * (q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10767718903049946049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (10767718903049946049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F00AtanP0 * (q11EdgeS000G039082F00AtanDown ^ 2)) = q11EdgeS000G039082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00AtanDown ^ 2) 0 q11EdgeS000G039082F00AtanP0 q11EdgeS000G039082F00AtanP1 q11EdgeS000G039082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9ff486104144e29 : q11EdgeS000G039082F00AtanP2 = N3.frac (115943770375099133440897423101810710401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanP2_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP2 = N3.frac (115943770375099133440897423101810710401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a9ff486104144e29
  have hBridge2 : q11EdgeS000G039082F00AtanP1 = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_cd806f1fdc18c2b5
  have hBridge3 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge10 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10767718903049946049 : Int) * (10767718903049946049 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (115943770375099133440897423101810710401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00AtanP1 * (q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (115943770375099133440897423101810710401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115943770375099133440897423101810710401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (115943770375099133440897423101810710401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F00AtanP1 * (q11EdgeS000G039082F00AtanDown ^ 2)) = q11EdgeS000G039082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00AtanDown ^ 2) 1 q11EdgeS000G039082F00AtanP1 q11EdgeS000G039082F00AtanP2 q11EdgeS000G039082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b082857602d5351 : q11EdgeS000G039082F00AtanP3 = N3.frac (1248449927958837272886870065716052681210923179833413155649) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanP3_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP3 = N3.frac (1248449927958837272886870065716052681210923179833413155649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5b082857602d5351
  have hBridge2 : q11EdgeS000G039082F00AtanP2 = N3.frac (115943770375099133440897423101810710401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a9ff486104144e29
  have hBridge3 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge10 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115943770375099133440897423101810710401 : Int) * (10767718903049946049 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1248449927958837272886870065716052681210923179833413155649 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00AtanP2 * (q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (1248449927958837272886870065716052681210923179833413155649) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1248449927958837272886870065716052681210923179833413155649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1248449927958837272886870065716052681210923179833413155649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F00AtanP2 * (q11EdgeS000G039082F00AtanDown ^ 2)) = q11EdgeS000G039082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00AtanDown ^ 2) 2 q11EdgeS000G039082F00AtanP2 q11EdgeS000G039082F00AtanP3 q11EdgeS000G039082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38cdd8b4a8d0f133 : q11EdgeS000G039082F00AtanP4 = N3.frac (13442957888793715450440798743530226669777577640875453375565813998356289580801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanP4_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP4 = N3.frac (13442957888793715450440798743530226669777577640875453375565813998356289580801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_38cdd8b4a8d0f133
  have hBridge2 : q11EdgeS000G039082F00AtanP3 = N3.frac (1248449927958837272886870065716052681210923179833413155649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5b082857602d5351
  have hBridge3 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge10 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1248449927958837272886870065716052681210923179833413155649 : Int) * (10767718903049946049 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (13442957888793715450440798743530226669777577640875453375565813998356289580801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00AtanP3 * (q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (13442957888793715450440798743530226669777577640875453375565813998356289580801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13442957888793715450440798743530226669777577640875453375565813998356289580801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (13442957888793715450440798743530226669777577640875453375565813998356289580801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F00AtanP3 * (q11EdgeS000G039082F00AtanDown ^ 2)) = q11EdgeS000G039082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00AtanDown ^ 2) 3 q11EdgeS000G039082F00AtanP3 q11EdgeS000G039082F00AtanP4 q11EdgeS000G039082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fcb3a362d1e6263 : q11EdgeS000G039082F00AtanP5 = N3.frac (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanP5_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP5 = N3.frac (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2fcb3a362d1e6263
  have hBridge2 : q11EdgeS000G039082F00AtanP4 = N3.frac (13442957888793715450440798743530226669777577640875453375565813998356289580801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_38cdd8b4a8d0f133
  have hBridge3 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge10 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13442957888793715450440798743530226669777577640875453375565813998356289580801 : Int) * (10767718903049946049 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00AtanP4 * (q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F00AtanP4 * (q11EdgeS000G039082F00AtanDown ^ 2)) = q11EdgeS000G039082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00AtanDown ^ 2) 4 q11EdgeS000G039082F00AtanP4 q11EdgeS000G039082F00AtanP5 q11EdgeS000G039082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ef87eb1ee04c416 : q11EdgeS000G039082F00AtanP6 = N3.frac (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanP6_exact : (q11EdgeS000G039082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G039082F00AtanP6 = N3.frac (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2ef87eb1ee04c416
  have hBridge2 : q11EdgeS000G039082F00AtanP5 = N3.frac (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2fcb3a362d1e6263
  have hBridge3 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3281420257 : Int) * (3281420257 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10767718903049946049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082F00AtanDown ^ 2) = (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanDown) := pow_two q11EdgeS000G039082F00AtanDown
  have hBridge10 : (q11EdgeS000G039082F00AtanDown ^ 2) = N3.frac (10767718903049946049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144749991772068484356733175775908843869682260703434582492727643507876255796819662740163876205249 : Int) * (10767718903049946049 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082F00AtanP5 * (q11EdgeS000G039082F00AtanDown ^ 2)) = N3.frac (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082F00AtanP5 * (q11EdgeS000G039082F00AtanDown ^ 2)) = q11EdgeS000G039082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082F00AtanDown ^ 2) 5 q11EdgeS000G039082F00AtanP5 q11EdgeS000G039082F00AtanP6 q11EdgeS000G039082F00AtanP5_exact hBridge19
def q11EdgeS000G039082F00AtanSeries : QI := ⟨((6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Rat) / (45045 * 2 ^ 481)), ((6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G039082F00AtanShifted : QI := ⟨((6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Rat) / (45045 * 2 ^ 481)), ((6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G039082F00AtanPositive : QI := ⟨((8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G039082F00AtanValue : QI := ⟨((850431225255 : Rat) / 549755813888), ((106303903157 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_fc830bcacdb4731f : q11EdgeS000G039082F00AtanSeries.lo = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26c97b0ceabf16e1 : q11EdgeS000G039082F00AtanSeries.hi = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanSeries_exact : atser q11EdgeS000G039082F00AtanRatio = q11EdgeS000G039082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082F00AtanRatio q11EdgeS000G039082F00AtanDown q11EdgeS000G039082F00AtanUp q11EdgeS000G039082F00AtanH0 q11EdgeS000G039082F00AtanP6 q11EdgeS000G039082F00AtanSeries
    q11EdgeS000G039082F00AtanDown_exact q11EdgeS000G039082F00AtanUp_exact q11EdgeS000G039082F00AtanH0_exact q11EdgeS000G039082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00AtanDown = N3.frac (3281420257) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G039082F00AtanUp = N3.frac (26251362057) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082F00AtanH0 = N3.frac (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_868c64f1da9baf55
  have hBridge7 : q11EdgeS000G039082F00AtanP6 = N3.frac (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2ef87eb1ee04c416
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3281420257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3281420257 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3281420257 : Int) * (8331422014540758583853828578232041034708360803616726377401754783499434965081296703224077560295717075409989785160837 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (27338896968129793769204586223616128697747255228252724798832345173921695242471854653786805316493504921591137061189848534875109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanH0) = N3.frac (27338896968129793769204586223616128697747255228252724798832345173921695242471854653786805316493504921591137061189848534875109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3281420257 : Int) * (1558627222620425976600352941480512478817682503315595130738380825155880705954577329127311836052395264350824300611201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) = N3.frac (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) / (13 : Rat)) = N3.frac (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((27338896968129793769204586223616128697747255228252724798832345173921695242471854653786805316493504921591137061189848534875109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanH0) - ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) / (13 : Rat))) = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((27338896968129793769204586223616128697747255228252724798832345173921695242471854653786805316493504921591137061189848534875109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (5114510941418314421585406135523689218733626776174263526015486207046882131194810569671317190778192733811664814673452442498657 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6713423117487980463318691605334355383206225782052067586204174409239613414975079301635701858143152825134491785948178383253450309434204995812025075433 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanH0) + ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) / (13 : Rat))) = N3.frac (6713423117487980463318691605334355383206225782052067586204174409239613414975079301635701858143152825134491785948178383253450309434204995812025075433) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26251362057 : Int) * 137438953472 - (3281420257 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G039082F00AtanUp - q11EdgeS000G039082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6713423117487980463318691605334355383206225782052067586204174409239613414975079301635701858143152825134491785948178383253450309434204995812025075433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanH0) + ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F00AtanUp - q11EdgeS000G039082F00AtanDown)) = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082F00AtanSeries.lo = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc830bcacdb4731f
  have hBridge52 : q11EdgeS000G039082F00AtanSeries.hi = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26c97b0ceabf16e1
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanH0) - ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) / (13 : Rat))) = q11EdgeS000G039082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanH0) + ((q11EdgeS000G039082F00AtanDown * q11EdgeS000G039082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G039082F00AtanUp - q11EdgeS000G039082F00AtanDown)) = q11EdgeS000G039082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0cb5c03683236851 : q11EdgeS000G039082F00AtanShifted.lo = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8535c374b319bf6 : q11EdgeS000G039082F00AtanShifted.hi = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanShifted_exact : atanS q11EdgeS000G039082F00AtanReduced = q11EdgeS000G039082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082F00AtanReduced q11EdgeS000G039082F00AtanRatio q11EdgeS000G039082F00AtanIndex q11EdgeS000G039082F00AtanSeries q11EdgeS000G039082F00AtanShifted
    q11EdgeS000G039082F00AtanIndex_exact q11EdgeS000G039082F00AtanRatio_exact q11EdgeS000G039082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00AtanSeries.lo = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fc830bcacdb4731f
  have hBridge5 : q11EdgeS000G039082F00AtanSeries.hi = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_26c97b0ceabf16e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082F00AtanSeries.lo) = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082F00AtanSeries.hi) = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082F00AtanShifted.lo = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0cb5c03683236851
  have hBridge17 : q11EdgeS000G039082F00AtanShifted.hi = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8535c374b319bf6
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082F00AtanSeries.lo) = q11EdgeS000G039082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082F00AtanSeries.hi) = q11EdgeS000G039082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3ee16d3e54c85994 : q11EdgeS000G039082F00AtanPositive.lo = N3.frac (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_240242639cacbc78 : q11EdgeS000G039082F00AtanPositive.hi = N3.frac (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G039082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082F00AtanPositive_exact : atanP q11EdgeS000G039082F00AtanMagnitude = q11EdgeS000G039082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082F00AtanMagnitude q11EdgeS000G039082F00AtanReduced q11EdgeS000G039082F00AtanShifted q11EdgeS000G039082F00AtanPositive
    q11EdgeS000G039082F00AtanReduced_exact q11EdgeS000G039082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00AtanMagnitude = N3.frac (14533606311061702901301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (14533606311061702901301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14186609561211702901300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082F00AtanShifted.lo = N3.frac (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0cb5c03683236851
  have hBridge24 : q11EdgeS000G039082F00AtanShifted.hi = N3.frac (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8535c374b319bf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (6713423117743765231567876077090560781068063002754878329111676300062892524522672244862795682019936230442315846969151412829655465567143012455469975273 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F00AtanShifted.hi) = N3.frac (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (6713423117487980463283248044510326464264638917532888419918350375680725768739791982220866964973972787886669557816085507608135472268517970385509382423 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F00AtanShifted.lo) = N3.frac (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082F00AtanPositive.lo = N3.frac (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3ee16d3e54c85994
  have hBridge46 : q11EdgeS000G039082F00AtanPositive.hi = N3.frac (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_240242639cacbc78
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082F00AtanShifted.hi) = q11EdgeS000G039082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082F00AtanShifted.lo) = q11EdgeS000G039082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082F00AtanValue_exact : atanI q11EdgeS000G039082F00AtanArgument = q11EdgeS000G039082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082F00AtanArgument q11EdgeS000G039082F00AtanMagnitude q11EdgeS000G039082F00AtanPositive q11EdgeS000G039082F00AtanValue
    q11EdgeS000G039082F00AtanMagnitude_exact q11EdgeS000G039082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00AtanArgument = N3.frac (14533606311061702901301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (14533606311061702901301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14533606311061702901301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082F00AtanPositive.lo = N3.frac (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3ee16d3e54c85994
  have hBridge10 : q11EdgeS000G039082F00AtanPositive.hi = N3.frac (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_240242639cacbc78
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700862450510 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1803343780709511015079618273514583548844082128466344241132520591347598542973111994286093729413912795559451631077892220102004718819606678244784697393967892858404864 rfl
  have hInt13 : (8298010019827391301587392360159295226858729275544862173027086854662003961346274945396414625227917174506023998008559592132684256279974021830886496077808945026294139 : Int) * 1099511627776 < ((1700862450510 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3560851602323626118045078351852892961869327422633189812305693720111937817772750675022346990667225656623104678140085735843027555978730907647772102606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G039082F00AtanPositive.lo) = N3.frac (1700862450510) 1099511627776 := root129_rdn_cert (1700862450510 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700862450512 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1803343810942792346308299334625277288565179160132556870195374730578823203005779624891129329100741871040270566303463371324142166014327328739741403411404597911093247 rfl
  have hInt17 : (8298010019832270008895032810962481128833011817914367514969259514683702016817454669424147043608603493211369879914649677422266776467776577970893803769282627584663173 : Int) * 1099511627776 ≤ (1700862450512 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3560851572090344786816397290742199222148230390966977183242839580880713157740083044417311390980396581142285742914514584620890108784010257152815396588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G039082F00AtanPositive.hi) = N3.frac (1700862450512) 1099511627776 := root129_rup_cert (1700862450512 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082F00AtanValue.lo = N3.frac (850431225255) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082F00AtanValue.hi = N3.frac (106303903157) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700862450510 : Int) * 549755813888 = (850431225255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082F00AtanPositive.lo) = q11EdgeS000G039082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700862450512 : Int) * 68719476736 = (106303903157 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082F00AtanPositive.hi) = q11EdgeS000G039082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082F00 : EV := ⟨⟨((329924989855 : Rat) / 1099511627776), ((329924989859 : Rat) / 1099511627776)⟩, ⟨((1172511145421 : Rat) / 1099511627776), ((586255572711 : Rat) / 549755813888)⟩, ⟨((850431225255 : Rat) / 549755813888), ((106303903157 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G039082F00AtU_exact : edge q11EdgeS000G039082F00U q11EdgeS000G039082Y = q11EdgeS000G039082F00 := by
  refine q11Edge082_exact q11EdgeS000G039082F00U q11EdgeS000G039082Y q11EdgeS000G039082F00LogArgument q11EdgeS000G039082F00AtanArgument q11EdgeS000G039082F00LogValue q11EdgeS000G039082F00AtanValue q11EdgeS000G039082F00
    q11EdgeS000G039082F00LogArgument_exact q11EdgeS000G039082F00AtanArgument_exact q11EdgeS000G039082F00LogValue_exact q11EdgeS000G039082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082F00U = N3.frac (14533606311061702901301) (5004592084224422245000) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (5004592084224422245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004592084224422244999 rfl
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (14533606311061702901301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14533606311061702901301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082F00LogValue.lo = N3.frac (1172511145421) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G039082F00LogValue.hi = N3.frac (586255572711) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172511145421 : Int) * (1099511627776 : Int) = (1172511145421 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) = N3.frac (1172511145421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (586255572711 : Int) * (549755813888 : Int) = (586255572711 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) = N3.frac (586255572711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082F00AtanValue.lo = N3.frac (850431225255) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082F00AtanValue.hi = N3.frac (106303903157) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172511145421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72999517645 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) - (1 : Rat)) = N3.frac (72999517645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100521437776095798618618855424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14533606311061702901301 : Int) * (72999517645 : Int) * (1100521437776095798618618855424000 : Int) = (212189250069966427925454008591229 : Int) * 5004592084224422245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) - (1 : Rat))) = N3.frac (212189250069966427925454008591229) (1100521437776095798618618855424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (850431225255 : Int) * (4298911866312874213353979904 : Int) = (461088861147559746033984375 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.lo) = N3.frac (461088861147559746033984375) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100521437776095798618618855424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100521437776095798618618855424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((212189250069966427925454008591229 : Int) * 4298911866312874213353979904 + (461088861147559746033984375 : Int) * 1100521437776095798618618855424000) * (1100521437776095798618618855424000 : Int) = (330227998523741722910154008591229 : Int) * 1100521437776095798618618855424000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.lo)) = N3.frac (330227998523741722910154008591229) (1100521437776095798618618855424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((586255572711 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36499758823 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) - (1 : Rat)) = N3.frac (36499758823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14533606311061702901301 : Int) * (36499758823 : Int) * (2751303594440239496546547138560000 : Int) = (530473125182182872969165872928723 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) - (1 : Rat))) = N3.frac (530473125182182872969165872928723) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18529792527210664712732672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (106303903157 : Int) * (18529792527210664712732672 : Int) = (1987451987707335898515625 : Int) * 1000918416844884449 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.hi) = N3.frac (1987451987707335898515625) (18529792527210664712732672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18529792527210664712732672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((530473125182182872969165872928723 : Int) * 18529792527210664712732672 + (1987451987707335898515625 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (825569996316968107180765872928723 : Int) * 2751303594440239496546547138560000 * 18529792527210664712732672 := rfl
  have hBridge77 : ((q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.hi)) = N3.frac (825569996316968107180765872928723) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100521437776095798618618855424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (329924989855 : Int) * 1100521437776095798618618855424000 ≤ (330227998523741722910154008591229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561366618394236895118774662856704 rfl
  have hInt80 : (330227998523741722910154008591229 : Int) * 1099511627776 < ((329924989855 : Int)+1) * 1100521437776095798618618855424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539154819381858903499844192567295 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.lo))) = N3.frac (329924989855) 1099511627776 := root129_rdn_cert (329924989855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((329924989859 : Int)-1) * 2751303594440239496546547138560000 < (825569996316968107180765872928723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520967290190928507882877430530047 rfl
  have hInt84 : (825569996316968107180765872928723 : Int) * 1099511627776 ≤ (329924989859 : Int) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1230336304249310988663669708029952 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.hi))) = N3.frac (329924989859) 1099511627776 := root129_rup_cert (329924989859 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082F00.g.lo = N3.frac (329924989855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (329924989855 : Int) * 1099511627776 = (329924989855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.lo))) = q11EdgeS000G039082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082F00.g.hi = N3.frac (329924989859) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (329924989859 : Int) * 1099511627776 = (329924989859 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082F00AtanValue.hi))) = q11EdgeS000G039082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082F00.l.lo = N3.frac (1172511145421) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172511145421 : Int) * 1099511627776 = (1172511145421 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.lo) = q11EdgeS000G039082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082F00.l.hi = N3.frac (586255572711) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (586255572711 : Int) * 549755813888 = (586255572711 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082F00LogValue.hi) = q11EdgeS000G039082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082F00.a.lo = N3.frac (850431225255) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850431225255 : Int) * 549755813888 = (850431225255 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082F00AtanValue.lo = q11EdgeS000G039082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082F00.a.hi = N3.frac (106303903157) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106303903157 : Int) * 68719476736 = (106303903157 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G039082F00AtanValue.hi = q11EdgeS000G039082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082F00_exact : edge (q11EdgeS000G039082X + frequencyEdge 0) q11EdgeS000G039082Y = q11EdgeS000G039082F00 := by
  rw [q11EdgeS000G039082F00U_exact]
  exact q11EdgeS000G039082F00AtU_exact

end Li2Lean.P0.Q11Data
end
